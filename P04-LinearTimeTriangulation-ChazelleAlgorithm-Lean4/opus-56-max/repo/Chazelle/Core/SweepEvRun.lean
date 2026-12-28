module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvLoop2

/-!
# The sweep (WP-D), stage 3: the event loop (RAM)

`loop_irs`: `while (dF < K1) body`, from `LoopInv`, ends in a configuration with `dF = 1` and the
outputs `RunOut`, given one iteration (`IterRel`) and the step and done mathematics.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo

@[expose] public section

variable {c cw cs co c' c₀ : Config} {W Kb : ℕ}

variable {P : Polygon} {J : Merge.Junction} {N₁ N₂ : NF}

/-- **The registers an iteration keeps.** -/
theorem iter_keep (h : IterRel P J N₁ N₂ c cw cs co c') :
    (agreesOn r c' c, KeepR r → ¬ KR r) ∧ c.nreg ALLOC ≤ c'.nreg ALLOC := by
  obtain ⟨hWO, hAw, ⟨-, -, -, hsO⟩, ⟨hregO, hAO, -⟩, ⟨hfrK, hAK, -⟩⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hfrW⟩ := hWO
  have hsA : cs.nreg ALLOC = cw.nreg ALLOC :=
    by grind
  refine ⟨fun r hr hk => ?_, by omega⟩
  have hb := band_sw_not ⟨hr.1, hr.2.1⟩
  grind

/-- The end of the loop. -/
def FinS (P : Polygon) (J : Merge.Junction) (N₁ N₂ : NF) (c₀ c : Config) : Prop :=
  c.nreg dF = 1 ∧ RunOut P J N₁ N₂ c₀ c

/-- The measure of the loop. -/
noncomputable def μL (P : Polygon) (J : Merge.Junction) (N₁ N₂ : NF) (c : Config) : ℕ :=
  if c.nreg dF = 0 then (keyS P J N₁ N₂ ∩ Ioi (P.keyOff J c)).ncard + 1 else 0

/-- **The outputs after the last iteration.** -/
theorem done_runOut (hL : LoopInv P J N₁ N₂ c₀ c)
    (hIR : IterRel P J N₁ N₂ c cw cs co c') (hOut : Out P J N₂ c'.finCfg)
    (hlC : c'.nreg lC ≤ logCap N₁ N₂) : RunOut P J N₁ N₂ c₀ c' := by
  obtain ⟨hk, hA⟩ := iter_keep hIR
  have esB : c'.nreg sB = c.nreg sB :=
    auto hk _ (auto keepR_of)
  have esC : c'.nreg sC = c.nreg sC :=
    auto hk _ (auto keepR_of)
  have elB : c'.nreg lB = c.nreg lB :=
    auto hk _ (auto keepR_of)
  have eTB : c'.nreg cTB = c.nreg cTB :=
    auto hk _ (auto keepR_of)
  obtain ⟨rs, ax, hlen, -, -, -, -, -, -, hsize⟩ := hL.stops
  have h0 := hL.tab0; have h1 := hL.lay1; have h2 := hL.lay2; have h4 := hL.lay4
  unfold logCap at h2 hlC
  refine ⟨hOut, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega <;> omega

/-- **The event loop.** -/
theorem loop_irs {body : Stmt}
    (hiter : ∀ c, IInv W c₀ c → LoopInv P J N₁ N₂ c₀ c → c.nreg ALLOC + Kb ≤ W →
      IRS P W c₀ body c Kb fun c' => ∃ cw cs co, IterRel P J N₁ N₂ c cw cs co c')
    (hstep : ∀ c cw cs co c', LoopInv P J N₁ N₂ c₀ c → IterRel P J N₁ N₂ c cw cs co c' →
      c'.nreg dF = 0 → LoopInv P J N₁ N₂ c₀ c' ∧
        (keyS P J N₁ N₂ ∩ Ioi (P.keyOff J c')).ncard < (keyS P J N₁ N₂ ∩ Ioi (P.keyOff J c)).ncard)
    (hdone : ∀ c cw cs co c', LoopInv P J N₁ N₂ c₀ c → IterRel P J N₁ N₂ c cw cs co c' →
      c'.nreg dF = 1 → Out P J N₂ c'.finCfg ∧ c'.nreg lC ≤ logCap N₁ N₂)
    (hfin : (keyS P J N₁ N₂).Finite)
 (hI : IInv W c₀ c) (hK1 : c.nreg K1 = 1) (hL : LoopInv P J N₁ N₂ c₀ c)
    (hroom : c.nreg ALLOC + (Kb + 2) * ((keyS P J N₁ N₂).ncard + 1) ≤ W) :
    IRS P W c₀ (.whileLtN dF K1 body) c ((Kb + 2) * ((keyS P J N₁ N₂).ncard + 1) + 2)
      (fun c' => FinS P J N₁ N₂ c₀ c') := by
  have hle : ∀ c : Config, μL P J N₁ N₂ c ≤ (keyS P J N₁ N₂).ncard + 1 := fun c => by
    unfold μL; split_ifs
    · have := Set.ncard_le_ncard (Set.inter_subset_left
        (t := Ioi (P.keyOff J c))) hfin
      omega
    omega
  have hμ : ∀ c : Config, LoopInv P J N₁ N₂ c₀ c →
      μL P J N₁ N₂ c = (keyS P J N₁ N₂ ∩ Ioi (P.keyOff J c)).ncard + 1 := fun c h => by
    unfold μL; rw [ite_eq_left h.done0]
  refine (IRS.while
      (fun c => c.nreg K1 = 1 ∧ (LoopInv P J N₁ N₂ c₀ c ∨ FinS P J N₁ N₂ c₀ c)) (μL P J N₁ N₂) Kb
      (by grind [μL])
      (fun c hIc ⟨hk, h⟩ ht hr => by
        have hLc : LoopInv P J N₁ N₂ c₀ c := by
          grind [FinS]
        refine (auto hiter c).mono le_rfl ?_
        rintro c' ⟨cw, cs, co, hIR⟩
        have hk' : c'.nreg K1 = 1 := by
          rw [auto ((iter_keep hIR).1) _ (auto keepR_of)]
          omega
        by_cases hd : c'.nreg dF = 0
        · grind
        · grind [μL, FinS, done_runOut, KeyOut, IterRel])
      hI (by grind) (by have := Nat.mul_le_mul_left (Kb + 2) (hle c); omega)).mono (by have := Nat.mul_le_mul_left (Kb + 2) (hle c); omega) ?_
  rintro c' ⟨⟨hk, h⟩, ht⟩
  rcases h with h | h
  · rw [hk, h.done0] at ht; omega
  omega
