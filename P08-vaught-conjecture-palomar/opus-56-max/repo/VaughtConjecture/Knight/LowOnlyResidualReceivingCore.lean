/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LowOnlyCofaceAttachmentCore

/-! # Exact receiving in the finite-characteristic residual

V-C's first-loss acquisition supplies the actual private context and strict
source gaps. Reidentifying its common root with the literal coface map feeds
the constructed legal LOW receiver. Finite-cover receiving plus its selected
separator certificate returns the enlarged donor exactly; restriction then
returns the original donor over the original tuple with a genuinely fresh point.

No receiver interface, physical chart, selected display, or cutoff is assumed.
A positive constant top-grade tail, absence of a globally rigid core, and the
donor's top-grade bound remain explicit. The target supplies exact consistency and finite-cut
receiving; no realization covering or modelhood is needed. The growth branch is separate.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.LowOnlyResidualReceiving
open TypeTower StageType KnightRealization Value ExtOrd CappedDonor LowOnly
noncomputable section
universe w

/-- In the residual finite-characteristic branch, every legal donor coface
whose tops have grade at most the characteristic occurs exactly over its root. -/
theorem receive_of_tail {M : Type w} {α : LimitStage} {W}
    (hcons : W.IsExactParentConsistent) (hFC : FiniteCutReceiving W) {K}
    (hcoin : KnightRealization.IsCoinitial {x : W.LabelledExt | x.type.topGrade = K}) (hKpos : 0 <
      K)
    (hres : ∀ {k} (B : Fin k ↪ M), ¬ TopSupportRigidCore.RigidCore W B)
    {n} (t) (p : S α.1 n) (hp : W.eval t = some p)
    (q) (hq : IsCoface p q)
    (hqK : ∀ d, q.label d = ⊤ → q.scheme.scheme.grade d ≤ K) :
    ∃ (y : M) (hy : y ∉ Set.range t), W.eval (snoc t y hy) = some q := by
  obtain ⟨k, u, CT, e, pR, Q, hQ, hCT, hu, hut, hQe, F, hF, hFp, hc, hr⟩ :=
    FirstLossLowFamily.exists_lowOnlyFamily_of_tail hcons hcoin hKpos hres t p hp q hq hqK
  obtain ⟨v, hv, hroot⟩ :=
    LowOnlyCofaceAttachment.receive_of_receiving hQ hCT hcons hFC u hu F hF hFp hc hr
  let v₀ := (onePointProj e).trans v
  have hval := (hcons v Q _ hv).trans hQe
  have hprefix : Fin.castSuccEmb.trans v₀ = t := by
    rw [← Function.Embedding.trans_assoc, castSuccEmb_trans_onePointProj,
      Function.Embedding.trans_assoc, hroot, ← Function.Embedding.trans_assoc, hut]
  have heq : snoc t _ (by
    rintro ⟨i, hi⟩
    have he : v₀ i.castSucc = v₀ (Fin.last n) :=
      (congrArg (fun f : Fin n ↪ M => f i) hprefix).trans hi
    grind) = v₀ := by
    apply Function.Embedding.ext
    intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast j =>
      exact (snoc_apply_castSucc _ _ _ j).trans
        (congrArg (fun f : Fin n ↪ M => f j) hprefix).symm
  grind

end
end VaughtConjecture.Knight.LowOnlyResidualReceiving
