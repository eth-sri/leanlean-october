module

public import Chazelle.Auto
public import Chazelle.Core.SpecMerge

/-!
# WP-E, part 3: the oracle costs are positive

The cost bound of `RestoreSpec` is a product `… · F γ · G γ · …` of the oracle costs.  A
procedure has to run at least one instruction, so the bound is only usable once `1 ≤ F γ` and
`1 ≤ G γ` are known.  Both follow from the oracle interfaces themselves, as soon as their
preconditions can be met:

* `exec_zero`: an execution of cost `0` changes nothing;
* `cutter_cost_pos`: the arc-cutter returns at least one piece and at most `G γ`, so
  `1 ≤ G γ`;
* `shooter_cost_pos`: if `F γ = 0`, the shooter would run in `0` steps, so its hit flag would be
  the one it was given; given `1` it must report a first hit, given `0` it must report no hit, on
  the same ray — a contradiction.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Chazelle.Machine (Stmt Exec)

variable {P : Polygon} {W k i v : ℕ} {s cu sh : Stmt} {c c' : Config} {B : Finset ℕ}
  {G H F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}

/-- **An execution of cost `0` changes nothing.** -/
theorem exec_zero
    (h : Exec P W s c c' k) (hk : k = 0) : c' = c := by
  induction h with
  | skip _ => rfl
  | instr _ _ _ _ => omega
  | seq _ _ ih₁ ih₂ =>
    grind
  | ifLtN_true _ _ _ => omega
  | ifLtN_false _ _ _ => omega
  | ifLtR_true _ _ _ => omega
  | ifLtR_false _ _ _ => omega
  | whileLtN_false _ _ => omega
  | whileLtN_true _ _ _ _ _ => omega
  | whileLtR_false _ _ => omega
  | whileLtR_true _ _ _ _ _ => omega

/-- **The arc-cutter costs at least one step**: from any configuration meeting its
precondition (with room), `1 ≤ G γ`. -/
theorem cutter_cost_pos
    (h : CutterOK cu B G H X Ok)
 (hw : WordsBounded W c)
    (hpre : P.GoodEnv ∧ hostWords P.n ≤ W ∧ X.holds P c.nmem (rd c bCut 13) (c.nreg ALLOC) ∧
      rd c bCut 9 ≤ X.cap P c.nmem (rd c bCut 13) ∧
      ModelDescWF P (c.nreg ALLOC) c.nmem (rd c bCut 0) ∧
      ∃ M, ModelDescAt c.nmem (rd c bCut 0) P.sheared M ∧ Ok P M ∧
        M.ProperPos P.sheared P.n ⟨rd c bCut 1, rd c bCut 2⟩ ∧
        M.ProperPos P.sheared P.n ⟨rd c bCut 3, rd c bCut 4⟩ ∧
        rd c bCut 1 < M.W.n ∧ rd c bCut 3 < M.W.n ∧
        (rd c bCut 2 = 0 ∨ M.InnerPt (M.pos P.sheared ⟨rd c bCut 1, rd c bCut 2⟩)) ∧
        (rd c bCut 4 = 0 ∨ M.InnerPt (M.pos P.sheared ⟨rd c bCut 3, rd c bCut 4⟩)) ∧
        M.arcWt (M.key P.sheared ⟨rd c bCut 1, rd c bCut 2⟩)
          (M.key P.sheared ⟨rd c bCut 3, rd c bCut 4⟩) ≤ rd c bCut 9)
    (hroom : c.nreg ALLOC + G (rd c bCut 9) ≤ W) : 1 ≤ G (rd c bCut 9) := by
  obtain ⟨c', k, -, -, hpost, -⟩ := auto h P W c
  obtain ⟨M, hM, -⟩ := hpre.2.2.2.2.2
  obtain ⟨-, -, hq, hq1, -⟩ := hpost M hM
  omega

/-- The configuration `c` with the hit-flag register of the shooter set to `v`. -/
def withFlag (c : Config) (v : ℕ) : Config :=
  { c with nreg := upd c.nreg (bandReg bShoot 10) v }

theorem withFlag_rd (c : Config) (v : ℕ) (hi : i ≠ 10) :
    rd (withFlag c v) bShoot i = rd c bShoot i := by
  unfold rd withFlag bandReg
  grind

theorem withFlag_flag (c : Config) (v : ℕ) : rd (withFlag c v) bShoot 10 = v := by
  unfold rd withFlag
  grind

theorem withFlag_alloc (c : Config) (v : ℕ) : (withFlag c v).nreg ALLOC = c.nreg ALLOC := by
  unfold withFlag ALLOC bandReg bShoot
  grind

theorem withFlag_originIn (c : Config) (v : ℕ) (o : Origin) :
    (withFlag c v).OriginIn (bandReg bShoot 5) o ↔ c.OriginIn (bandReg bShoot 5) o := by
  have e : ∀ j, j ≤ 2 → (withFlag c v).nreg (bandReg bShoot 5 + j) =
      c.nreg (bandReg bShoot 5 + j) := by
    intro j hj
    unfold withFlag bandReg bShoot
    grind
  have e0 := auto e 0
  have e1 := auto e 1
  have e2 := auto e 2
  simp only [add_zero] at e0
  cases o with
  | sym p =>
    cases p with
    | vtx i => simp only [Config.OriginIn, Config.SymPtIn, e0, e1]
    | onEdge a b => simp only [Config.OriginIn, Config.SymPtIn, e0, e1, e2]
  | walk x => grind [Config.OriginIn]

theorem withFlag_wb (hw : WordsBounded W c) (hv : v ≤ W) :
    WordsBounded W (withFlag c v) := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨fun r => ?_, h2⟩
  unfold withFlag
  grind

/-- **The ray-shooter costs at least one step**: from any configuration meeting its
precondition (with room), `1 ≤ F γ`. -/
theorem shooter_cost_pos
    (h : ShooterOK sh B F X Ok)
 (hw : WordsBounded W c)
    (hpre : P.GoodEnv ∧ hostWords P.n ≤ W ∧
      X.holds P c.nmem (rd c bShoot 13) (c.nreg ALLOC) ∧
      rd c bShoot 9 ≤ X.cap P c.nmem (rd c bShoot 13) ∧
      ModelDescWF P (c.nreg ALLOC) c.nmem (rd c bShoot 0) ∧
      (c.nmem (rd c bShoot 0) = 0 → ∀ H C, ChainDescAt c.nmem (rd c bShoot 0 + 1) P.sheared H C →
        HostRegular P.sheared.n H) ∧
      ∃ M, ModelDescAt c.nmem (rd c bShoot 0) P.sheared M ∧ Ok P M ∧
        M.ProperPos P.sheared P.n ⟨rd c bShoot 1, rd c bShoot 2⟩ ∧
        M.ProperPos P.sheared P.n ⟨rd c bShoot 3, rd c bShoot 4⟩ ∧
        rd c bShoot 1 < M.W.n ∧ rd c bShoot 3 < M.W.n ∧
        (rd c bShoot 2 = 0 ∨ M.InnerPt (M.pos P.sheared ⟨rd c bShoot 1, rd c bShoot 2⟩)) ∧
        (rd c bShoot 4 = 0 ∨ M.InnerPt (M.pos P.sheared ⟨rd c bShoot 3, rd c bShoot 4⟩)) ∧
        M.arcWt (M.key P.sheared ⟨rd c bShoot 1, rd c bShoot 2⟩)
          (M.key P.sheared ⟨rd c bShoot 3, rd c bShoot 4⟩) ≤ rd c bShoot 9 ∧
        ∃ o, o.Lt P.n M ∧ c.OriginIn (bandReg bShoot 5) o ∧
          ((∃ p, o = .walk ⟨p, 0⟩) ∨ (M.InnerPt (o.eval M P.sheared) ∧
            ∀ x, o = .walk x → M.ProperPos P.sheared P.n x)) ∧
          o.eval M P.sheared ∉ M.arcSet (M.key P.sheared ⟨rd c bShoot 1, rd c bShoot 2⟩)
            (M.key P.sheared ⟨rd c bShoot 3, rd c bShoot 4⟩))
    (hroom : c.nreg ALLOC + F (rd c bShoot 9) ≤ W) : 1 ≤ F (rd c bShoot 9) := by
  by_contra hF
  obtain ⟨hG⟩ := hpre
  have r : ∀ v i, i ≠ 10 → i < 10000 → rd (withFlag c v) bShoot i = rd c bShoot i :=
    fun v i h1 h2 => withFlag_rd c v h1
  -- run the shooter from `c` with flag `v`
  have run : ∀ v, v ≤ 1 → ∃ c', c' = withFlag c v ∧
      (∀ M' o', ModelDescAt c.nmem (rd c bShoot 0) P.sheared M' →
        c.OriginIn (bandReg bShoot 5) o' →
        (rd c' bShoot 10 = 1 → ∃ t, FirstHit (M'.arcSet (M'.key P.sheared ⟨rd c bShoot 1,
            rd c bShoot 2⟩) (M'.key P.sheared ⟨rd c bShoot 3, rd c bShoot 4⟩))
          (o'.eval M' P.sheared) (dirOf (rd c bShoot 8)) t) ∧
        (rd c' bShoot 10 ≠ 1 → NoHit (M'.arcSet (M'.key P.sheared ⟨rd c bShoot 1,
            rd c bShoot 2⟩) (M'.key P.sheared ⟨rd c bShoot 3, rd c bShoot 4⟩))
          (o'.eval M' P.sheared) (dirOf (rd c bShoot 8)))) := by
    intro v hv
    obtain ⟨c', k, ex, hk, hpost, -⟩ := h P W (withFlag c v) (withFlag_wb hw (auto le_trans)) (by
        simp only [r v 0 (by decide) (by decide), r v 1 (by decide) (by decide),
          r v 2 (by decide) (by decide), r v 3 (by decide) (by decide),
          r v 4 (by decide) (by decide), r v 9 (by decide) (by decide),
          r v 13 (by decide) (by decide), withFlag_alloc, withFlag_originIn]
        grind [withFlag])
      (by grind [withFlag_alloc])
    beta_reduce at hk
    rwd [r, show F (rd c bShoot 9) = 0 by omega] at hk
    refine ⟨c', auto exec_zero, fun M' o' hM' ho' => ?_⟩
    grind [withFlag, withFlag_originIn]
  obtain ⟨c₁, rfl, h₁⟩ := run 1 le_rfl
  obtain ⟨c₀, rfl, h₀⟩ := auto run 0
  grind [NoHit, FirstHit, withFlag_flag]
