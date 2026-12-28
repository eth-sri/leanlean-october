/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CapReceivingModel
public import VaughtConjecture.Knight.ActualOccurrence

/-! # Complete positive-root cap receiving using an actual positive chart

The finite singleton attachment is constructed by the ordinary finite supplier.
No actual singleton chart, target modelhood, uniformity or dominance is assumed.
-/

@[expose] public section

namespace VaughtConjecture.Knight.FiniteCutReceiving
open TypeTower StageType KnightRealization Value ExtOrd CellScheme.restrictFace
universe w
variable {α : LimitStage} {M : Type w} {R : KnightRealization α M}

/-- Receiving over nonempty roots, up to any comparison of labels, bootstraps receiving over
the empty root: a coface of the empty root extends to a coface of a realized chart. -/
theorem exists_of_positive (hne : Nonempty M) (hcons : R.IsExactParentConsistent)
    (hcover : R.IsInitialSegmentCovering) {g : ExtOrd → ExtOrd}
    (hpos : ∀ {n}, 0 < n → ∀ (t) (p : S α.1 n), R.eval t = some p →
      ∀ q : S α.1 _, IsCoface p q → ∃ (y : M) (hy : y ∉ Set.range t) (r : S α.1 _),
        R.eval (snoc t y hy) = some r ∧ ∃ he : r.scheme = q.scheme,
          ∀ d, g (r.label d) = g (q.label (SemScheme.castCell he d))) {n} (t)
    (p : S α.1 n) (hp : R.eval t = some p) (q) (hq : IsCoface p q) :
    ∃ (y : M) (hy : y ∉ Set.range t) (r : S α.1 _), R.eval (snoc t y hy) = some r ∧
      ∃ he : r.scheme = q.scheme, ∀ d, g (r.label d) = g (q.label (SemScheme.castCell he d)) := by
  obtain _ | n := n
  swap
  · grind
  obtain ⟨x⟩ := hne
  obtain ⟨k, u, _, hu⟩ := hcover ⟨fun _ : Fin 1 => x, fun a b _ => by omega⟩
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hu
  have hk : 0 < 1 + k := by omega
  obtain ⟨Q, hQ, hQq, -⟩ := FixedHeight.exists_coface α.2 hk P .ofIsEmpty p
    (FixedHeight.typeMap_zero ..) q hq
  obtain ⟨y, hy, r, hr, he, hcap⟩ := hpos hk u P hP Q hQ
  obtain ⟨s, hs, hsq, hsl⟩ := exists_restriction_with_map _
    _ (congrArg scheme (restrictFace_eq_of_typeMap_eq_some hQq)) _
    (fun _ => rfl) he
  obtain ⟨hy', -, hev⟩ := restrict_actual_extension hcons .ofIsEmpty
    (Function.Embedding.ext fun i => i.elim0) hy hr hs
  exact ⟨y, hy', s, hev, hsq, fun d => (congrArg g (label_mapCell hs d).symm).trans ((hcap _).trans
    (congrArg g ((congrArg (fun x => Q.label _)
      (hsl (SemScheme.castCell hsq d))).trans (label_mapCell hQq _))))⟩

/-- Nonemptiness and covering supply the positive chart, without a model request clause. -/
theorem of_positive (hne : Nonempty M) (hcons : R.IsExactParentConsistent)
    (hcover : R.IsInitialSegmentCovering)
    (hpos : ∀ {n}, 0 < n → ∀ (t) (p : S α.1 n), R.eval t = some p →
      ∀ q : S α.1 _, IsCoface p q →
        ∀ δ : ExtOrd, ⊥ < δ → δ < ofOrd α.1 →
          ∃ (y : M) (hy : y ∉ Set.range t) (r : S α.1 _),
            R.eval (snoc t y hy) = some r ∧ ∃ he : r.scheme = q.scheme,
              ∀ d, min (r.label d) δ = min (q.label (SemScheme.castCell he d)) δ) :
    FiniteCutReceiving R := fun t p hp q hq δ hδ hδα =>
  exists_of_positive (g := (min · δ)) hne hcons hcover
    (fun hn t p hp q hq => hpos hn t p hp q hq δ hδ hδα) t p hp q hq

end VaughtConjecture.Knight.FiniteCutReceiving
