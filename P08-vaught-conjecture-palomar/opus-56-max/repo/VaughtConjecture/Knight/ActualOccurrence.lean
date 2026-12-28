/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.FiniteTupleGeometry
public import VaughtConjecture.Knight.Terminal

/-! # Literal restriction of actual occurrences

Coordinate geometry and exact parent consistency restrict an already realized
extension to any named subroot. This does not realize a chosen labelling, assert
readback, or use covering or any existential model clause. Literal face identities
separately identify the restricted scheme and its installed occurrence map.

The hollow, stable and ordinary receiving applications share this transport;
their lawful-row constructions, realization mechanisms and readback proofs remain
separate. Historical names for the coordinate geometry are preserved.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight
open TypeTower KnightRealization StageType

namespace StageType

/-- Restrict to a literal semantic face and identify every installed occurrence.
No assertion about the restricted labels is an input. -/
theorem exists_restriction_with_map {α m n E P} (f : Fin m ↪ Fin n)
    (hv) (he : E.restrictFace f hv = P)
    (occ : Cell P.scheme → Cell E.scheme)
    (hocc : ∀ d, CellScheme.restrictFace.toCell E.scheme f hv
      (SemScheme.castCell he.symm d) = occ d)
    {r} (hr : r.scheme = E) :
    ∃ s : S α m, ∃ hs : typeMap f r = some s, ∃ hp : s.scheme = P,
      ∀ d, mapCell hs (SemScheme.castCell hp.symm d) = SemScheme.castCell hr.symm (occ d) := by
  obtain ⟨Er, v, hb, hlaw⟩ := r
  dsimp at hr
  subst Er
  let r : S α n := ⟨E, v, hb, hlaw⟩
  exact ⟨r.restrictFace f hv, typeMap_eq_some _ _ hv, he, hocc⟩

end StageType

namespace KnightRealization
universe w
variable {M : Type w} {m n : ℕ}

/-- Keep the actual witness point while restricting its occurrence to a named
subroot. The tuple equation is exported for later stable-value transport. -/
theorem restrict_actual_extension {α} {W : KnightRealization α M}
    (hW : W.IsExactParentConsistent) (e)
    {u : Fin n ↪ M} {t : Fin m ↪ M} (ht : e.trans u = t)
    {y} (hy) {r : S α.1 _} {s}
    (hr : W.eval (snoc u y hy) = some r) (hs : typeMap (onePointProj e) r = some s) :
    ∃ hyRoot : y ∉ Set.range t,
      (onePointProj e).trans (snoc u y hy) = snoc t y hyRoot ∧
      W.eval (snoc t y hyRoot) = some s := by
  subst t
  have hyRoot : y ∉ Set.range (e.trans u) := fun ⟨i, hi⟩ => by aesop
  have he := onePointProj_trans_snoc e u y hy hyRoot
  refine ⟨hyRoot, he, ?_⟩
  rwa [← he, hW]

end KnightRealization
end VaughtConjecture.Knight
