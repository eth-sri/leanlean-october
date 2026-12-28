module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvXContracts
public import Chazelle.Core.DownPhaseDrvXPos2
public import Chazelle.Core.DownPhaseDrvXKept

/-!
# Down phase, extraction (D6): glue B (`PostMath`)

For the hypotheses `XHyp` of a region and values `v` agreeing with the chain, the bit `li` and the
host, the triple list `xL P v NR #chords` (the triples `xT` of the kept records `kl`) describes the
kept chords exactly (`XCtx.kept_iff`, `XCtx.kept_pos`), without repetition (the records of `NR`
have distinct chords), attached in the interior model, in range, and with every end on the closure
of an arc of the region.

* `mem_kl`, `kl_nodup`: the kept record list;
* **`postMath : PostMath`**.
-/

namespace Chazelle.Core.DrvX

open Set
open BuildNF (buildNF)
open DrvR (regHost OnArcKey endPos)

@[expose] public section

section GlueB

variable {i t : ℕ}

variable {P : Polygon} {v : XV} {NR : NF}

/-- Membership in the kept record list. -/
theorem mem_kl : t ∈ kl P v NR i ↔ t < i ∧ kR P v (NR.chord t) := by
  unfold kl; simp

/-- The kept record list has no repetition. -/
theorem kl_nodup (i : ℕ) : (kl P v NR i).Nodup := List.nodup_range.filter _

/-- The chord record `t < #chords` is a member of the record list. -/
theorem chord_mem_chords (ht : t < NR.chords.length) : NR.chord t ∈ NR.chords := by
  grind [NF.chord]

end GlueB

set_option hygiene false

local macro "intro_t" : tactic => `(tactic| (
    intro t ht
    obtain ⟨htK, hk⟩ := mem_kl.1 ht
    rw [hxT]))

/-- **Glue B**: the triples of the kept chord records describe the kept chords. -/
theorem postMath : PostMath := by
  intro P li L E reg r C NR v X hm hT hβ hli hH
  obtain ⟨i0, g, Y⟩ := X.ctx
  set K := NR.chords.length with hKdef
  -- the values agree with the chain, the bit and the host
  have hxT : ∀ t, xT P v NR t = xTriple P.sheared.n
      (regHost li P.sheared.n (buildNF P.sheared.interiorModel P.sheared L E) r) li C.m C.topIdx
      C.sideBeta (NR.chord t).h (NR.chord t).lp (NR.chord t).rp := by
    intro t; unfold xT; grind
  have hkR : ∀ t, t < NR.nChords → (kR P v (NR.chord t) ↔
      ((NR.chord t).toSet C.model P.sheared ∩ reg r).Nonempty) := by
    intro t ht; unfold kR; rw [hm, hT, hβ, hli, hH]; exact Y.kept_iff ht
  -- the facts of a kept record
  have hset : ∀ t ∈ kl P v NR K, (recOf (xT P v NR t)).toSet P.sheared.interiorModel P.sheared =
      (NR.chord t).toSet C.model P.sheared := by
    intro_t
    exact (Y.kept_pos htK ((hkR t htK).1 hk)).1
  have hatt : ∀ t ∈ kl P v NR K, (recOf (xT P v NR t)).Attached P.sheared.interiorModel P.sheared ∧
      (xT P v NR t).1 < P.sheared.n := by
    intro_t
    have hp := Y.kept_pos htK ((hkR t htK).1 hk)
    exact ⟨hp.2.1, hp.2.2.1⟩
  have hon : ∀ t ∈ kl P v NR K,
      (∃ j ∈ ((buildNF P.sheared.interiorModel P.sheared L E).region r).arcs,
        OnArcKey P.sheared (buildNF P.sheared.interiorModel P.sheared L E) j
          (recOf (xT P v NR t)).lpos) ∧
      (∃ j ∈ ((buildNF P.sheared.interiorModel P.sheared L E).region r).arcs,
        OnArcKey P.sheared (buildNF P.sheared.interiorModel P.sheared L E) j
          (recOf (xT P v NR t)).rpos) := by
    intro_t
    have hp := Y.kept_pos htK ((hkR t htK).1 hk)
    exact ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
  refine_script_2
  · -- the kept chords
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      unfold xL at hy
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
      obtain ⟨htK, hk⟩ := mem_kl.1 ht
      rw [hset t ht]
      exact ⟨⟨NR.chord t, chord_mem_chords htK, rfl⟩, (hkR t htK).1 hk⟩
    · rintro ⟨⟨c, hc, rfl⟩, hne⟩
      obtain ⟨t, htK, rfl⟩ := List.getElem_of_mem hc
      have hct : NR.chord t = NR.chords[t] := by
        grind [NF.chord]
      have ht : t ∈ kl P v NR K := mem_kl.2 ⟨htK, (hkR t htK).2 (by rwa [hct])⟩
      grind [xL]
  · -- no repetition
    rw [show (xL P v NR K).map (fun y => (recOf y).toSet P.sheared.interiorModel P.sheared) =
        (kl P v NR K).map (fun t => (NR.chord t).toSet C.model P.sheared) by
        unfold xL
        rw [List.map_map]
        exact auto List.map_congr_left]
    exact (kl_nodup K).map_on fun t ht t' ht' h =>
      X.hNR.2.1 t t' (mem_kl.1 ht).1 (mem_kl.1 ht').1 h
  · -- attached, in range
    grind [xL]
  · -- the ends on arcs of the region
    intro q hq
    grind [endPos, xL]
