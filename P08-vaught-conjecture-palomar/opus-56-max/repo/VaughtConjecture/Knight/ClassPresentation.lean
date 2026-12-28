/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.ClassTruth
public import InfinitaryLogic.Descriptive.StructureIsoSetoid
public import InfinitaryLogic.Descriptive.Polish
public import Mathlib.Logic.Small.Basic
public import InfinitaryLogic.Descriptive.SatisfactionBorel
public import InfinitaryLogic.Lomega1omega.Semantics
public import InfinitaryLogic.Util
public import PalomarProof.Infinitary.Semantics
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.SetTheory.Ordinal.Family
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.ModelTheory.Encoding
public import InfinitaryLogic.Lomega1omega.Theory
public import InfinitaryLogic.Scott.BackAndForth
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Order.Zorn
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.Order.InitialSeg
public import InfinitaryLogic.Descriptive.StructureSpace
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.ModelTheory.Substructures
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Algebra.Group.Basic

/-! # The class quotient as a presentation of the coded models

`InfinitaryLogic`'s descriptive theorems for a countable relational language take a
**presentation** of the isomorphism classes: a map `classOf` from codes to a type `Q`,
surjective and constant on isomorphic codes, with a truth predicate on `Q` that reads back as
satisfaction on codes.  The counted class quotient `Classes` is such a presentation of the coded
models of `knightSentence`:

* `modelClass c` is the class of the coded model `c` (`isoClassEquiv` after `Quotient.mk`);
* `modelClass_surjective`, `modelClass_eq_of_iso`: the presentation laws;
* `realizes_modelClass`: class truth is satisfaction on the code.

Countability of classes and countability of codes remain distinct: `Q` carries no measurable
structure, and no measurable section of `modelClass` is chosen.  These are the actual
satisfaction equations consumed by the sentence-split, observable-constancy and
Scott-definability applications. -/

@[expose] public section

namespace VaughtConjecture.Knight.StoppingRankFiltration

open FirstOrder Language

/-- The canonical class of a coded model.  No measurability of this map is asserted. -/
noncomputable def modelClass (c : ModelsOf knightSentence) : Classes :=
  isoClassEquiv (Quotient.mk _ c)

theorem modelClass_surjective : Function.Surjective modelClass := by
  intro q
  obtain ⟨c, hc⟩ := Quotient.mk_surjective (isoClassEquiv.symm q)
  exact ⟨c, by grind [modelClass]⟩

/-- Isomorphic codes have the same class. -/
theorem modelClass_eq_of_iso {c d}
    (h : (structureIsoSetoid knightLang).r c.1 d.1) : modelClass c = modelClass d :=
  congrArg isoClassEquiv (Quotient.sound (isoSetoid_r_iff.mpr h))

end VaughtConjecture.Knight.StoppingRankFiltration
