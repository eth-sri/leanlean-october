module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShotListGCut

/-!
# The model-generic shot list, part 3: one shot and the running minimum

The leaf of the cutting recursion shoots at the piece of level `3` (`R + 70 … R + 73`) with the
ray shooter `sh`, as in the sweep's `ShotList.leaf`; a hit is compared with the running minimum
(`BestG`: flag `R + 20`, position `R + 21`, `R + 22`) by the abscissa comparison `xc` (`XG`),
twice, in the direction of the ray (`R + 35`).

* `leafHitG_exec`: a hit extends the running minimum;
* `leafG_exec`: one shot extends the running minimum by the piece.
-/

namespace Chazelle.Core.ShotListG

open Machine Machine.Stmt Programs SignK SweepPrim ShotList
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

@[expose] public section

/-! ## The programs -/

variable {P : Polygon} {W R K : ℕ} {M : Model} {E : Config → Prop} {Bo Bs : Finset ℕ}
  {Y : ℝ → Prop} {xc : ℕ → ℕ → ℕ → ℕ → Stmt} {Bx : ℕ → Bool} {S A : Set Point}

/-- The candidate's position into `R + 244`, `R + 245`. -/
def candList (R : ℕ) : List (ℕ × ℕ) := [(R + 244, 140011), (R + 245, 140012)]

/-- Accept the candidate. -/
def leafAccG (R : ℕ) : Stmt :=
  .instr (.constN (R + 20) 1) ;; block (copies [(R + 21, R + 244), (R + 22, R + 245)])

/-- The bits `cand < best` (`R + 246`) and `best < cand` (`R + 247`) of the abscissae. -/
def leafCmpG (xc : ℕ → ℕ → ℕ → ℕ → Stmt) (R : ℕ) : Stmt :=
  xc (R + 244) (R + 245) (R + 21) (R + 22) ;; .instr (.copyN (R + 246) 50210) ;;
    xc (R + 21) (R + 22) (R + 244) (R + 245) ;; .instr (.copyN (R + 247) 50210)

/-- Accept if the candidate comes first along the ray. -/
def leafDecG (R : ℕ) : Stmt :=
  .ifLtN (R + 30) (R + 35) (.ifLtN (R + 30) (R + 246) (leafAccG R) .skip)
    (.ifLtN (R + 30) (R + 247) (leafAccG R) .skip)

/-- A hit: accept it if there is no minimum yet, else compare. -/
def leafHitG (xc : ℕ → ℕ → ℕ → ℕ → Stmt) (R : ℕ) : Stmt :=
  block (copies (candList R)) ;;
    .ifLtN (R + 20) (R + 31) (leafAccG R) (leafCmpG xc R ;; leafDecG R)

/-- **The leaf**: one shot at the piece of level `3`, and the running minimum. -/
def leafG (xc : ℕ → ℕ → ℕ → ℕ → Stmt) (sh : Stmt) (R : ℕ) : Stmt :=
  leafSet R ;; sh ;; .ifLtN (R + 31) 140010 .skip (.ifLtN 140010 (R + 31) .skip
    (leafHitG xc R))

/-! ## Execution of the blocks -/

/-- **Accepting the candidate.** -/
theorem leafAccG_exec (c : Config) (hw : WordsBounded W c)
    (hW : 1 ≤ W) :
    runsEq P W (leafAccG R) c 3 c', c'.nreg (R + 20) = 1 ∧
      c'.nreg (R + 21) = c.nreg (R + 244) ∧ c'.nreg (R + 22) = c.nreg (R + 245) ∧
      FrameB (fun r => decide (R + 20 ≤ r ∧ r < R + 23)) c c' := by
  have_e₁_3
  obtain ⟨c₂, e₂, v₂, f₂⟩ := auto copies_run (P := P) [(R + 21, R + 244), (R + 22, R + 245)] c₁
    e₁.wb_right _
    (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v₂
  obtain ⟨a1⟩ := v₂
  refine ⟨c₂, _, e₁ ;; e₂, rfl, ?_, by grind, by grind,
    ?_⟩
  · grind
  · have fb : FrameB (fun r => decide (R + 20 ≤ r ∧ r < R + 23)) c₁ c₂ :=
      frameB_mono f₂ fun r hr => by simp at hr; simp only [decide_eq_true_eq]; omega
    grind

/-- The write set of `leafCmpG`. -/
def BcmpG (R : ℕ) (Bx : ℕ → Bool) (r : ℕ) : Bool := decide (R + 246 ≤ r ∧ r < R + 248) || Bx r

attribute [grind =] BcmpG

/-- **Comparing the abscissae** of the candidate (`R + 244`, `R + 245`) and of the minimum
(`R + 21`, `R + 22`). -/
theorem leafCmpG_exec (hR : RegsOK R)
 (hBo : oracleBands ⊆ Bo) (hS : Stable Bo W R E)
 (hx : XG P W M R E Y xc Bx K) (hBx : OpW Bx) (c : Config)
    (hw : WordsBounded W c) (hctx : KCtx P W M R E c)
    (hpc : M.ProperPos P.sheared P.n ⟨c.nreg (R + 244), c.nreg (R + 245)⟩)
    (hec : c.nreg (R + 244) < M.W.n)
    (hpb : M.ProperPos P.sheared P.n ⟨c.nreg (R + 21), c.nreg (R + 22)⟩)
    (heb : c.nreg (R + 21) < M.W.n)
    (hy : (M.pos P.sheared ⟨c.nreg (R + 244), c.nreg (R + 245)⟩).2 =
      (M.pos P.sheared ⟨c.nreg (R + 21), c.nreg (R + 22)⟩).2)
    (hY : Y (M.pos P.sheared ⟨c.nreg (R + 244), c.nreg (R + 245)⟩).2)
    (hroom : c.nreg ALLOC + K ≤ W) :
    runs P W (leafCmpG xc R) c (2 * K + 2) c',
      BitIs c' (R + 246) ((M.pos P.sheared ⟨c.nreg (R + 244), c.nreg (R + 245)⟩).1 <
        (M.pos P.sheared ⟨c.nreg (R + 21), c.nreg (R + 22)⟩).1) ∧
      BitIs c' (R + 247) ((M.pos P.sheared ⟨c.nreg (R + 21), c.nreg (R + 22)⟩).1 <
        (M.pos P.sheared ⟨c.nreg (R + 244), c.nreg (R + 245)⟩).1) ∧
      FrameB (BcmpG R Bx) c c' := by
  obtain ⟨c₁, k₁, e₁, hk₁, b₁, f₁⟩ := auto hx (R + 244) (R + 245) (R + 21) (R + 22) _
    _ _ _ c
  have e₂ := Exec.copyN (P := P) e₁.wb_right (R + 246) 50210
  set c₂ := { c₁ with nreg := upd c₁.nreg (R + 246) (c₁.nreg 50210) } with hc₂
  have kR1 : agreesOn r c₁ c, R ≤ r → r < R + 300 := fun r h1 h2 =>
    f₁.1 r (auto opW_R)
  have hA2 : c₂.nreg ALLOC = c.nreg ALLOC := by
    rw [hc₂]; simp only [upd, show ALLOC ≠ R + 246 by grind, ↓reduceIte]
    exact f₁.1 _ (opW_alloc hBx)
  have F12 : FrameB (BcmpG R Bx) c c₂ := by
    grind
  have q := fun i (hi : i < 300) (hne : i ≠ 246) => auto (show ∀ r, R ≤ r → r < R + 300 → r ≠ R + 246 → c₂.nreg r = c.nreg r by grind) (R + i)
  obtain ⟨c₃, k₃, e₃, hk₃, b₃, f₃⟩ := auto hx (R + 21) (R + 22) (R + 244) (R + 245) _
    _ _ _ c₂ e₂.wb_right (KCtx.of_frameB hR hBo hS hctx e₂.wb_right F12 fun r hr => by
      simp only [BcmpG, Bool.or_eq_true, decide_eq_true_eq] at hr
      rcases hr with hr | hr
      · omega
      · exact Or.inr (Or.inr (hBx r hr)))
  rwd [q, q, q,
    q] at b₃
  refine ⟨_, _, e₁ ;; e₂ ;; e₃ ;; Exec.copyN e₃.wb_right (R + 247) 50210, by omega, ?_, ?_, ?_⟩
  · -- the first bit survives
    have b2 : BitIs c₂ (R + 246) ((M.pos P.sheared ⟨c.nreg (R + 244), c.nreg (R + 245)⟩).1 <
        (M.pos P.sheared ⟨c.nreg (R + 21), c.nreg (R + 22)⟩).1) :=
      ⟨by rw [hc₂]; simp only [upd_same]; exact b₁.1,
        by rw [hc₂]; simp only [upd_same]; exact b₁.2⟩
    refine b2.of_eq ?_
    simp only [upd, show R + 246 ≠ R + 247 by omega, ↓reduceIte]
    exact f₃.1 _ (auto opW_R)
  all_goals grind [BitIs]

/-! ## The running minimum after one hit -/

/-- The write set of `leafHitG`. -/
def BhitG (R : ℕ) (Bx : ℕ → Bool) (r : ℕ) : Bool :=
  decide (R + 20 ≤ r ∧ r < R + 23) || decide (R + 244 ≤ r ∧ r < R + 248) || Bx r

attribute [grind =] BhitG

theorem wrG_hit (hBx : OpW Bx) : WrG R (BhitG R Bx) := fun r hr => by
  simp only [BhitG, Bool.or_eq_true, decide_eq_true_eq] at hr
  rcases hr with (hr | hr) | hr
  · omega
  · omega
  · exact Or.inr (Or.inr (hBx r hr))

/-- **A hit updates the running minimum.** -/
theorem leafHitG_exec (hR : RegsOK R)
 (hBo : oracleBands ⊆ Bo) (hS : Stable Bo W R E)
 (hx : XG P W M R E Y xc Bx K) (hBx : OpW Bx) (c : Config)
    (hw : WordsBounded W c) (hctx : KCtx P W M R E c)
 {z : Point} {σ t : ℝ} (hA : FirstHit A z σ t)
    (he : c.nreg 140011 < M.W.n)
    (hp : M.ProperPos P.sheared P.n ⟨c.nreg 140011, c.nreg 140012⟩)
    (hpos : M.pos P.sheared ⟨c.nreg 140011, c.nreg 140012⟩ = rayPt z σ t)
    (hz : Y z.2) (hσb : BitIs c (R + 35) (c.nreg (R + 6) = 1)) (hσ : σ = dirOf (c.nreg (R + 6)))
    (hbest : BestG P M R c S z σ) (hroom : c.nreg ALLOC + K ≤ W) :
    runs P W (leafHitG xc R) c (2 * K + 20) c', BestG P M R c' (S ∪ A) z σ ∧
      FrameB (BhitG R Bx) c c' := by
  have h := hR; obtain ⟨-, -, hHW, -, -, h30, h31, -⟩ := id hctx
  have hkc : (candList R).length = 2 := rfl
  obtain ⟨c₁, e₁, v₁, f₁⟩ := copies_run (P := P) (candList R) c hw (by grind [candList])
    (by simp [candList])
  simp only [candList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at v₁
  obtain ⟨p44, p45⟩ := v₁
  have k1 : agreesOn r c₁ c, r ≠ R + 244 → r ≠ R + 245 := fun r h1 h2 =>
    f₁.1 r (by grind [candList])
  have hA1 : c₁.nreg ALLOC = c.nreg ALLOC := auto k1
  have best₁ : BestG P M R c₁ S z σ := auto hbest.congr
  have f₁' : FrameB (BhitG R Bx) c c₁ := (frameB_mono) f₁ fun r hr => by
    simp [candList] at hr; simp only [BhitG, Bool.or_eq_true, decide_eq_true_eq]; omega
  have accept : ∀ cc, WordsBounded W cc → FrameB (BhitG R Bx) c cc →
      cc.nreg (R + 244) = c.nreg 140011 → cc.nreg (R + 245) = c.nreg 140012 →
      (NoHit S z σ ∨ ∃ tb, FirstHit S z σ tb ∧ t ≤ tb) →
      runsEq P W (leafAccG R) cc 3 c', BestG P M R c' (S ∪ A) z σ ∧
        FrameB (BhitG R Bx) c c' := by
    intro cc hcc fcc h44 h45 hS'
    obtain ⟨c', k, ex, hk, a0, a1, a2, fa⟩ := leafAccG_exec cc hcc (by grind)
    refine ⟨c', k, ex, hk, ⟨by omega, fun _ => ⟨t, ?_, ?_, ?_, ?_⟩, by omega⟩,
      fcc.trans (auto (frameB_mono) fa)⟩
    · rcases hS' with hS' | ⟨tb⟩
      · exact firstHit_union_right hS' hA
      grind [FirstHit]
    all_goals grind
  have_c31
  · -- no minimum yet
    obtain ⟨c', k, ex, hk, hb, fr⟩ := accept c₁ e₁.wb_right f₁' p44 p45 (Or.inl (best₁.2.2 (by omega)))
    exact ⟨c', _, e₁ ;; .ifLtN_true hf ex, by omega, hb, fr⟩
  -- compare with the minimum
  have hf1 : c₁.nreg (R + 20) = 1 := by have := best₁.1; omega
  obtain ⟨tb, htb, hpb, heb, hposb⟩ := best₁.2.1 hf1
  obtain ⟨c₂, k₂, e₂, hk₂, b46, b47, f₂⟩ := auto leafCmpG_exec hR hBo hS hx hBx c₁ e₁.wb_right (KCtx.of_frameB hR hBo hS hctx e₁.wb_right f₁' (wrG_hit hBx))
  rw [p44, p45, hpos, hposb] at b46 b47
  have k2 : agreesOn r c₂ c₁, R ≤ r → r < R + 246 := fun r h1 h2 =>
    f₂.1 r (by simp only [BcmpG, opW_R hBx hR h1 (by omega), Bool.or_false,
      decide_eq_false_iff_not]; omega)
  have f₂' := f₁'.trans ((frameB_mono) f₂ ((by grind)))
  -- keeping the minimum
  have keep : tb ≤ t → BestG P M R c₂ (S ∪ A) z σ := fun hle => by
    grind [BestG, FirstHit]
  have_r35
  by_cases hs : c₂.nreg (R + 30) < c₂.nreg (R + 35)
  · -- `σ = 1`: accept iff `xc < xb`
    have_hv_4
    · have hlt := ord.2 (b46.2.1 (by have := b46.1; omega))
      obtain ⟨c', k, ex, hk, hbest', fr⟩ := auto accept c₂
      exact_c_14
    · exact_c₂_2
  · -- `σ = -1`: accept iff `xb < xc`
    have_hv_2
    · have hlt := ord.2 (b47.2.1 (by have := b47.1; omega))
      obtain ⟨c', k, ex, hk, hbest', fr⟩ := auto accept c₂
      exact_c_13
    · exact_c₂

/-! ## The leaf with the shooter -/

/-- **One shot at the piece of level `3`**: the running minimum extends to the piece. -/
theorem leafG_exec {sh : Stmt} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hsh : ShooterOKE sh Bs F X Ok) (hBs : Bs ⊆ Bo)
    (hXl : X.CapLocal) (hR : RegsOK R)
    (hRB : bandOf R ∉ Bo) (hBo : oracleBands ⊆ Bo) (hS : Stable Bo W R E)
 (hx : XG P W M R E Y xc Bx K) (hBx : OpW Bx) (c : Config)
    (hw : WordsBounded W c) (hctx : ShotCtxG P W X Ok R M E c)
    (hp1 : M.ProperPos P.sheared P.n (c.pieceR (R + 70)).1)
    (hp2 : M.ProperPos P.sheared P.n (c.pieceR (R + 70)).2)
    (he1 : (c.pieceR (R + 70)).1.edge < M.W.n) (he2 : (c.pieceR (R + 70)).2.edge < M.W.n)
    (hi1 : (c.pieceR (R + 70)).1.hgt = 0 ∨ M.InnerPt (M.pos P.sheared (c.pieceR (R + 70)).1))
    (hi2 : (c.pieceR (R + 70)).2.hgt = 0 ∨ M.InnerPt (M.pos P.sheared (c.pieceR (R + 70)).2))
    (hwt : M.arcWt (M.key P.sheared (c.pieceR (R + 70)).1) (M.key P.sheared (c.pieceR (R + 70)).2) ≤
      c.nreg (R + 7))
    {o : Origin} (ho : c.OriginIn (R + 3) o) (hol : o.Lt P.n M)
    (hof : (∃ q, o = .walk ⟨q, 0⟩) ∨ (M.InnerPt (o.eval M P.sheared) ∧
      ∀ x, o = .walk x → M.ProperPos P.sheared P.n x))
    (hon : o.eval M P.sheared ∉ M.arcSet (M.key P.sheared (c.pieceR (R + 70)).1)
      (M.key P.sheared (c.pieceR (R + 70)).2))
    (hoy : Y (o.eval M P.sheared).2)
    (hbest : BestG P M R c S (o.eval M P.sheared) (dirOf (c.nreg (R + 6))))
    (hroom : c.nreg ALLOC + F (c.nreg (R + 7)) + (2 * K + 50) ≤ W) :
    ∃ c' k, Exec P W (leafG xc sh R) c c' k ∧ k ≤ F (c.nreg (R + 7)) + (2 * K + 50) ∧
      BestG P M R c' (S ∪ M.arcSet (M.key P.sheared (c.pieceR (R + 70)).1)
        (M.key P.sheared (c.pieceR (R + 70)).2)) (o.eval M P.sheared) (dirOf (c.nreg (R + 6))) ∧
      FrameR Bo (fun r => (R + 20 ≤ r ∧ r < R + 23) ∨ (R + 244 ≤ r ∧ r < R + 248)) c c' k := by
  have h := hR; set Q := P.sheared
  set_z_2
  set_A_4
  -- the shooter's inputs
  obtain_c₁_3
  have_hA1
  have hM1 := f₁.2.2.1
  have hR1 : ∀ i, i < 300 → c₁.nreg (R + i) = c.nreg (R + i) := by grind
  have hctx0 := hctx
  obtain ⟨⟨hE, hG, hHW, hMD, hmwf, h30, h31, h34⟩, hX, hcap, hOk, hσb, hreg⟩ := hctx0
  have_hO1
  -- the shot
  obtain ⟨c₂, k₂, e₂, hk₂, post₂, fr₂⟩ := hsh P W c₁ e₁.wb_right
    ⟨hG, hHW, by rw [rd_shoot, s13, hM1, hA1]; omega,
      by rw [rd_shoot, rd_shoot, s9, s13, hM1]; omega,
      by rw [rd_shoot, s0, hM1, hA1]; omega, by rwa [rd_shoot, s0, hM1], M,
      by rw [rd_shoot, s0, hM1]; omega, hOk,
      by rwa [rd_shoot, rd_shoot, s1, s2], by rwa [rd_shoot, rd_shoot, s3, s4],
      by rwa [rd_shoot, s1], by rwa [rd_shoot, s3],
      by rwa [rd_shoot, rd_shoot, s1, s2], by rwa [rd_shoot, rd_shoot, s3, s4],
      by rwa [rd_shoot, rd_shoot, rd_shoot, rd_shoot, rd_shoot, s1, s2, s3, s4, s9],
      o, hol, hO1, hof, by rwa [rd_shoot, rd_shoot, rd_shoot, rd_shoot, s1, s2, s3, s4]⟩
    (by rw [hA1]; show _ + F (rd c₁ bShoot 9) ≤ W; rw [rd_shoot, s9]; omega)
  replace hk₂ : k₂ ≤ F (c.nreg (R + 7)) := by
    have h2 : k₂ ≤ F (rd c₁ bShoot 9) := hk₂
    rw [rd_shoot, s9] at h2; omega
  have post := post₂ M o (by rw [rd_shoot, s0, hM1]; omega) hO1
  simp only [rd_shoot, Nat.reduceAdd, s1, s2, s3, s4, s8] at post
  obtain ⟨hhit, hnoh⟩ := post
  -- registers of the caller's block survive the shot
  have hR2 : ∀ i, i < 300 → c₂.nreg (R + i) = c.nreg (R + i) := fun i hi => by
    rw [auto fr₂.1 _ fun hb => band_RB hR hRB hi (hBs hb), hR1 i hi]
  have F01 : FrameR Bo (fun _ => False) c c₁ k₁ := FrameR.of_frameB f₁ (fun r hr => by
    right; simp [setList] at hr; exact hBo (auto band_shoot)) (by simp [setList, ALLOC]) _
  have F12 : FrameR Bo (fun _ => False) c₁ c₂ k₂ :=
    (FrameR.of_frame fr₂).mono hBs (fun _ h => h) le_rfl
  have F02 := F01.trans F12
  have w₂ := e₂.wb_right
  have ctx₂ :=
    auto ShotCtxG.frame hXl hS hctx w₂ F02 _ fun i hi => auto hR2 i
  have best₂ := hbest.congr (auto hR2 20) (auto hR2 21)
    (auto hR2 22)
  have Fw : ∀ {cc cc' : Config} {kk : ℕ}, FrameR Bo (fun _ => False) cc cc' kk →
      FrameR Bo (fun r => (R + 20 ≤ r ∧ r < R + 23) ∨ (R + 244 ≤ r ∧ r < R + 248))
        cc cc' kk := fun hf => auto hf.mono
  have c31 : c₂.nreg (R + 31) = 1 := by grind
  -- no hit
  have nohit : c₂.nreg 140010 ≠ 1 → BestG P M R c₂ (S ∪ A) z σ := fun hne => by
    refine_1
  by_cases g1 : c₂.nreg (R + 31) < c₂.nreg 140010
  · refine ⟨c₂, _, e₁ ;; e₂ ;; .ifLtN_true g1 (.skip w₂), by omega,
      by grind, ?_⟩
    exact auto (Fw F02).mono
  by_cases g2 : c₂.nreg 140010 < c₂.nreg (R + 31)
  · refine ⟨c₂, _, e₁ ;; e₂ ;; .ifLtN_false g1 (.ifLtN_true g2 (.skip w₂)), by omega,
      by grind, ?_⟩
    exact auto (Fw F02).mono
  -- a hit
  obtain ⟨t, htA, hpp, hpe, hpos⟩ := auto hhit
  obtain ⟨c₃, k₃, e₃, hk₃, best₃, f₃⟩ := auto leafHitG_exec hR hBo hS hx hBx c₂ w₂ ctx₂.1 htA
    hpe hpp hpos hoy ctx₂.2.2.2.2.1
  refine ⟨c₃, _, e₁ ;; e₂ ;; .ifLtN_false g1 (.ifLtN_false g2 e₃), by omega, best₃, ?_⟩
  have F23 : FrameR Bo (fun r => (R + 20 ≤ r ∧ r < R + 23) ∨ (R + 244 ≤ r ∧ r < R + 248))
      c₂ c₃ k₃ := FrameR.of_frameB f₃ (fun r hr => by
    simp only [BhitG, Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with (h' | h') | h'
    · omega
    · omega
    · exact Or.inr (hBo (hBx r h').1)) ((wrG_hit hBx).alloc hR) _
  exact auto ((Fw F02).trans F23).mono
