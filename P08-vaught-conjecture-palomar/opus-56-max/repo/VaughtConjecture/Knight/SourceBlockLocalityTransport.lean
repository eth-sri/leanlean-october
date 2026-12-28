/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PrefixFaithfulInterpolation

/-! # Positive-cap agreement repairs locality composition

For a bounded-commuting scalar image of a respecting labelling, the only remaining
locality condition is the capped bottom pattern on each actual source block.
This is necessary and sufficient, independent of off-row witness choices.
Agreement below any nonbottom cap with a respecting ambient supplies that pattern.
No global faithful outer shifter, bottom reflection, or extra visibility grade is
needed. This does not construct the scalar map or the replacement base labelling.
-/

@[expose] public section

namespace VaughtConjecture.Knight.SharpWitnessComposition

open Transform Value ExtOrd

/-- A normalized witness supplies bounded commutation at its own grade. -/
theorem boundedMap_of_witness {m τ}
    (hτ : Witness (gTop m) τ) : BoundedMap m τ where
  bot := hτ.bot
  mono := hτ.mono
  comm x k i hk hi := hτ.clause5 x k (by simp_all [gTop_of_le]) i hi

/-- The outer scalar map needs bounded commutation, not a global faithful witness. -/
theorem BoundedMap.comp_witness {m K σ ν}
    (hν : BoundedMap K ν) (hσ : Witness (gTop m) σ) (hmK : m ≤ K) :
    BoundedMap m (ν ∘ σ) where
  bot := by simp [Function.comp_apply, hσ.bot, hν.bot]
  mono := hν.mono.comp hσ.mono
  comm x k i hk hi := by
    simp_all
    rw [(boundedMap_of_witness hσ).comm x k i hk hi, hν.comm _ k i (hk.trans hmK) hi]

section Scheme

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
  {sem : Semantics D} {BJ : Finset ι × ℕ}

/-- One implication per actual pair of source occurrences. No auxiliary floor values occur. -/
def RowBlockBottom (sem : Semantics D) (BJ)
    (r : D.below BJ → ExtOrd) : Prop :=
  ∀ (c d e ),
    blockFloor (sem.E c.1 d) = blockFloor (sem.E c.1 e) →
    min (r (c.incl d)) (r c) = ⊥ →
    min (r (c.incl e)) (r c) = ⊥

/-- Actual respect forces the source-block bottom law, using normalized local witnesses. -/
theorem rowBlockBottom_of_respects {q}
    (hq : RespectsSemanticsBelow sem BJ q) : RowBlockBottom sem BJ q := by
  obtain ⟨C⟩ := exists_localCharts hq
  intro c d e hb hz
  rw [← C.read] at hz
  rw [← C.read]
  exact witness_bot_of_same_block (C.witness c) hb hz

/-- For a scalar image of a respecting labelling, the source-block bottom law is exact.
The test is stated entirely in terms of semantic sources and actual capped target labels. -/
theorem map_respects_iff_rowBlockBottom {r}
    (hr : RespectsSemanticsBelow sem BJ r) {K ν}
    (hK : ∀ d : D.below BJ, D.grade d.1 ≤ K) (hν : BoundedMap K ν) :
    RespectsSemanticsBelow sem BJ (fun d => ν (r d)) ↔
      RowBlockBottom sem BJ fun d => ν (r d) := by
  constructor
  · exact rowBlockBottom_of_respects
  intro hb
  obtain ⟨C⟩ := exists_localCharts hr
  exact ⟨by
    intro d
    have h := hν.comm (r d) _ _ (hK d) le_rfl
    rwa [← hr.orderly] at h, by
    intro c
    classical
    let _ := Fintype.ofFinite (D.below (D.cell c.1))
    let s := Finset.univ.image (sem.E c.1)
    let hf := hν.comp_witness (C.witness c) (hK c)
    obtain ⟨τ, hτ, hread⟩ := hf.interpolate s (by
      intro x hx y hy hxy hz
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy
      change ν _ = ⊥
      change ν _ = ⊥ at hz
      rw [C.read, hν.mono.map_min] at hz
      rw [C.read, hν.mono.map_min]
      exact hb c d e hxy hz)
    apply hτ.transformsTo
    intro d
    have hd : D.grade d.1 ≤ D.grade c.1 := d.2.2
    rw [gTop_of_le hd, min_top_right,
      hread _ (by grind)]
    change min .. =
      ν _
    rw [C.read, hν.mono.map_min], by
  intro d c hs hg
  obtain ⟨e, he, hde⟩ := hr.availability d c hs hg
  exact ⟨e, he, hν.mono hde⟩⟩

/-- Equal cellwise bottom flags give equal capped bottom flags at every controller. -/
theorem rowBlockBottom_of_same_pattern {q r}
    (hq : RowBlockBottom sem BJ q) (hpattern : ∀ d, r d = ⊥ ↔ q d = ⊥) :
    RowBlockBottom sem BJ r := by
  have he (c d ) :
      min (r (c.incl d)) (r c) = ⊥ ↔
        min (q (c.incl d)) (q c) = ⊥ := by
    grind
  intro c d e hb hz
  exact (he c e).mpr (hq c d e hb (by grind))

/-- Capped agreement at a nonbottom cap preserves the cellwise bottom flag. -/
theorem bottom_pattern_of_cap_agreement {X : Type*} {q r : X → ExtOrd} {γ}
    (hγ : γ ≠ ⊥) (hag : ∀ d, min (r d) γ = min (q d) γ) :
    ∀ d, r d = ⊥ ↔ q d = ⊥ := by
  grind

/-- Positive-cap agreement supplies all the source-block checks. The transformed labelling's
respect is a conclusion, not an assumption. The cap need not satisfy a visibility hypothesis. -/
theorem map_respects_of_positive_cap_agreement {q r}
    (hr : RespectsSemanticsBelow sem BJ r) (hq : RespectsSemanticsBelow sem BJ q)
    {K ν} (hK : ∀ d : D.below BJ, D.grade d.1 ≤ K)
    (hν : BoundedMap K ν) {γ} (hγ : γ ≠ ⊥)
    (hag : ∀ d, min (ν (r d)) γ = min (q d) γ) :
    RespectsSemanticsBelow sem BJ fun d => ν (r d) := by
  apply (map_respects_iff_rowBlockBottom hr hK hν).mpr
  exact rowBlockBottom_of_same_pattern (rowBlockBottom_of_respects hq)
    (by grind)

end Scheme

end VaughtConjecture.Knight.SharpWitnessComposition
