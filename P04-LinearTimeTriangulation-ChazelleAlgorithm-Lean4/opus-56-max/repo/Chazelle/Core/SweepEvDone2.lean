module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvDone
public import Chazelle.Core.SweepEvStepL0

/-!
# The sweep (WP-D), stage 3: the last iteration (task L2), the outputs

`done_out`: from `EvEnv`, `LoopInv` at the start of the last iteration, `IterRel` and `dF = 1`,
given that no cut of `F₂⁺` lies after the last key (`hnc`, the shared step-1 fact), the outputs
`Out` and the size of the log.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo WalkEmbed SweepRam Sweep
open Chazelle.Visibility (rayPt)

@[expose] public section

section done

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {J : Merge.Junction} {N₁ N₂ : NF} {c₀ c cw cs co c' : Config}

set_option maxHeartbeats 8000000 in
/-- **The outputs of the last iteration.** -/
theorem done_out (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hL : LoopInv P J N₁ N₂ c₀ c)
    (hIt : IterRel P J N₁ N₂ c cw cs co c') (hd : c'.nreg dF = 1)
    (hnc : NoCutIn J (N₂.F J.right.model P.sheared) (P.keyOff J c)
      J.whole.model.W.n) :
    Out P J N₂ c'.finCfg ∧ c'.nreg lC ≤ logCap N₁ N₂ := by
  set S₂ := N₂.F J.right.model P.sheared with hS₂def
  have hIt' := hIt
  obtain ⟨⟨rs₀, -, -, -, -, -, -, -, -, -, hWm, hWr⟩, hAw, ⟨hRm, -, -, hRr⟩,
    ⟨hBfr, hBA, A, hB⟩, hK⟩ := hIt'
  -- the no-candidate case of the next key
  have hnone : co.nreg bF ≠ 1 ∧ ¬ co.nreg sP < co.nreg sC ∧ co.nreg wX ≠ 0 := by
    by_contra h
    have := (hK.2.2.2 (by tauto)).1
    omega
  obtain ⟨-, hlC, hmK⟩ := hK.2.2.1 hnone
  -- registers
  have keepK : agreesOn r c' co, 240000 ≤ r ∧ r < 250000 → ¬ KR r := fun r hr hk =>
    auto hK.1 r (band_sw_not hr)
  have eSB : c'.nreg sB = c.nreg sB := by
    rw [auto keepK _ _ (by unfold KR kE kH kN kL sP dF lC sB sw; omega)]
    exact auto done_iter_keep hIt _ _
      ⟨by grind, by grind⟩
      (by unfold OrgR CandR BestR LblR sB bF bE bH bN bL sw; omega) (by unfold LR oK oS sB sw; omega)
  have eSC : c'.nreg sC = c.nreg sC := by
    rw [auto keepK _ _ (by unfold KR kE kH kN kL sP dF lC sC sw; omega)]
    exact auto done_iter_keep hIt _ _
      ⟨by grind, by grind⟩
      (by unfold OrgR CandR BestR LblR sC bF bE bH bN bL sw; omega) (by unfold LR oK oS sC sw; omega)
  have eLB : c'.nreg lB = c.nreg lB := by
    rw [auto keepK _ _ (by unfold KR kE kH kN kL sP dF lC lB sw; omega)]
    exact auto done_iter_keep hIt _ _
      ⟨by grind, by grind⟩
      (by unfold OrgR CandR BestR LblR lB bF bE bH bN bL sw; omega) (by unfold LR oK oS lB sw; omega)
  have eTB : c'.nreg cTB = c.nreg cTB := by
    rw [auto keepK _ _ (by unfold KR kE kH kN kL sP dF lC cTB sw; omega)]
    exact auto done_iter_keep hIt _ _
      ⟨by grind, by grind⟩
      (by unfold OrgR CandR BestR LblR cTB bF bE bH bN bL sw; omega)
      (by unfold LR oK oS cTB sw; omega)
  have eLC : c'.nreg lC = c.nreg lC := by
    rw [hlC]
    exact auto done_iter_keep hIt _ _
      ⟨by grind, by grind⟩
      (by unfold OrgR CandR BestR LblR lC bF bE bH bN bL sw; omega) (by unfold LR oK oS lC sw; omega)
  have eTBs : cs.nreg cTB = c.nreg cTB := by
    rwd [hRr,
      auto hWr _ (band_sw_not (by grind))]
  have hT0 : c.nreg cTB = c₀.nreg cTB := by rw [hL.tab0, E.hTA]
  -- the allocators
  have hAs := auto hRr ALLOC
  have hAco : c.nreg ALLOC ≤ co.nreg ALLOC := by omega
  -- the memory outside the table
  have memC : ∀ x, x < c.nreg ALLOC → (x < c.nreg cTB ∨ c.nreg cTB + 6 * N₂.nChords ≤ x) →
      c'.nmem x = c.nmem x := fun x hx hxT => by
    rwd [hmK]
    exact auto done_iter_mem
  -- the layout
  have l1 := hL.lay1
  have l2 := hL.lay2
  have l4 := hL.lay4
  -- the size of the log
  obtain ⟨-, hcnt⟩ := countTask P J N₁ N₂ E.hP E.hNF₁ E.hNF₂
  have hmeas := hL.meas
  have hcap : c.nreg lC ≤ logCap N₁ N₂ := by
    grind [logCap, keyS]
  -- the table
  set T := c.nreg cTB with hTdef
  have tabF : ∀ j, j < 2 * N₂.nChords →
      c'.nmem (T + 3 * j) ≤ 1 ∧
      (c'.nmem (T + 3 * j) = 1 → CandOK P J S₂ (J.endOrigin P.sheared N₂ j) (endDir j)
        (c'.nmem (T + 3 * j + 1)) (c'.nmem (T + 3 * j + 2))) ∧
      (c.nmem (T + 3 * j) = 1 → c'.nmem (T + 3 * j) = 1) := by
    intro j hj
    have hTA : T + 3 * j + 2 < c.nreg ALLOC := by omega
    have mc : ∀ x, x ≤ T + 3 * j + 2 → c'.nmem x = co.nmem x := by grind
    obtain ⟨t0, t1, -⟩ := hL.tab j hj
    rcases hB.slot j hj with ⟨s0, s1, s2⟩ | ⟨e, h, hA, s0, s1, s2⟩
    · grind
    · rw [eTBs] at s0 s1 s2
      rwd [mc, s0, mc, s1, mc, s2]
      exact ⟨le_rfl, fun _ => (hB.acc _ hA).2.2, fun _ => rfl⟩
  -- the parts of the output
  obtain ⟨rs, -, hrl, -, hsr, -, hsok, hsw, -⟩ := hL.stops
  obtain ⟨ls, hll, hlr, hlw, hlp, hlast⟩ := hL.log
  obtain ⟨f200, f201, f300, f301, f302, fm⟩ := fin_rd c'
  refine ⟨⟨rs, ls, ?_, ?_, hsok, hsw, ?_, ?_, ?_, hlw, ?_, ?_⟩, by omega⟩
  · omega
  · rw [fm, f200, eSB]
    intro i hi
    obtain ⟨a0⟩ := hsr i hi
    refine_script_3
    · rw [auto memC]; omega
    · rw [auto memC]; omega
    · rw [auto memC]; omega
    · rw [auto memC]; omega
    · rw [auto memC]; omega
  · omega
  · rw [fm, f300, eLB]
    intro i hi
    obtain ⟨a0⟩ := hlr i hi
    refine_script_4
    · rw [auto memC]; omega
    · rw [auto memC]; omega
    · rw [auto memC]; omega
    · rw [auto memC]; omega
    · rw [auto memC]; omega
    · rw [auto memC]; omega
    · rw [auto memC]; omega
  · -- the log
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hlp
    refine ⟨p1, p2, p3, p4, p5, fun x hx => ?_, p6⟩
    unfold logOf at hx
    rw [List.getLast?_map, hlast] at hx
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hnc
  · -- the table
    rw [fm, f302, eTB]
    intro j hj haR hav hat
    obtain_hc
    obtain ⟨hfr, ha₂, -⟩ := right_hit_end (E.hNF₂.1.2.1 hc) ha
    have hfree := auto whole_free_end E.hP
    obtain ⟨g0, g1, g2⟩ := tabF j hj
    refine ⟨hfree, ?_⟩
    unfold tabOf
    split_ifs with hf
    · grind [CandOK]
    · refine le_antisymm (by
          rw [auto whole_hitParam_eq_min J (le_trans ha₂ J.right_top_le), ← right_hitParam_eq J ha₂]
          exact min_le_right _ _) (not_lt.1 fun hlt => ?_)
      obtain ⟨-, p, t, hp, ht0, ht1, hatt, hpt, hLst, -⟩ :=
        auto (originTask J P.sheared N₂ E.hP E.hNF₂ (F₂plus_chordFamily E)).1 j
      by_cases ho : J.oW (p + t) ≤ P.keyOff J c
      · exact hf (g2 (auto (hL.tab j hj).2.2 ⟨haR, hav, hat⟩ hlt p t))
      · have hpn : p + t < J.whole.model.W.n := by
          have : (p : ℝ) + 1 ≤ J.whole.model.W.n := by exact_mod_cast hp
          linarith
        refine hnc (p + t) ⟨_, auto shoot_end_mem, p, t, hatt, rfl⟩ (by positivity) hpn
          ⟨lt_of_not_ge ho, ?_⟩
        exact off_lt hpn (Nat.cast_nonneg _)
  grind [CandOK]
