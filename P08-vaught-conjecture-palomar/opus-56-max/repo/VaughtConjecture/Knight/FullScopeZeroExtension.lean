module

public import VaughtConjecture.Knight.FullScopeBountiful
public import VaughtConjecture.Knight.Domain

/-!
# Extending a full-scope lower labelling by bottom

This explicit extension preserves respect for every semantics: lower-grade controllers see
the original labelling, and every higher controller has bottom target. Availability stays
within a grade. No consistency, completeness, or bountifulness assumption is required.
This is a grade extension, not an extension across a proper scope.
-/

@[expose] public section

set_option autoImplicit false

namespace VaughtConjecture.Knight

open Transform Value ExtOrd

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A} {K : ℕ}

namespace CellScheme

/-- A lower labelling at full scope, with bottom at every higher-grade cell. -/
noncomputable def zeroAbove (q : D.below (A, K) → ExtOrd) (d : Cell D) : ExtOrd :=
  if hd : D.grade d ≤ K then
    q ⟨d, D.isPlan.subset_of_mem (D.scope_mem_plan d), hd⟩ else ⊥

theorem zeroAbove_low (q) (d : D.below (A, K)) :
    zeroAbove q d.1 = q d := by
  have hd : D.grade d.1 ≤ K := d.2.2
  rw [zeroAbove, dite_of_pos hd]
  rfl

theorem zeroAbove_high (q : D.below (A, K) → ExtOrd) {d} (hd : ¬ D.grade d ≤ K) :
    zeroAbove q d = ⊥ := by grind [zeroAbove]

end CellScheme

/-- Extending a respecting full-scope lower labelling by bottom preserves respect. -/
theorem RespectsSemanticsBelow.zeroAbove {sem : Semantics D} {q}
    (hq : RespectsSemanticsBelow sem (A, K) q) :
    RespectsSemantics sem (CellScheme.zeroAbove q) := by
  have mem (d ) (hd : D.grade d ≤ K) : GradedLe _ (A, K) :=
    ⟨D.isPlan.subset_of_mem (D.scope_mem_plan d), hd⟩
  exact ⟨by
    intro d
    by_cases D.grade d ≤ K
    · rw [CellScheme.zeroAbove_low q ⟨d, by grind⟩]
      exact hq.orderly _
    simp_all [CellScheme.zeroAbove_high], by
    intro Sig
    by_cases hSig : D.grade Sig ≤ K
    · refine transformsTo_congr rfl rfl ?_ (hq.locality ⟨Sig, by grind⟩)
      funext d
      rw [CellScheme.zeroAbove_low q ⟨Sig, by grind⟩,
        CellScheme.zeroAbove_low q ⟨d.1, mem d.1 (d.2.2.trans hSig)⟩]
      rfl
    grind [TransformsTo.to_bot, CellScheme.zeroAbove_high], by
    intro Sig Xi₀ hs hg
    by_cases D.grade Sig ≤ K
    · obtain ⟨Xi, hc, hle⟩ :=
        hq.availability ⟨Sig, by grind⟩ ⟨Xi₀, by grind⟩ hs hg
      refine ⟨Xi.1, hc, ?_⟩
      rwa [CellScheme.zeroAbove_low q ⟨Sig, by grind⟩, CellScheme.zeroAbove_low]
    grind [CellScheme.zeroAbove_high]⟩

end VaughtConjecture.Knight
