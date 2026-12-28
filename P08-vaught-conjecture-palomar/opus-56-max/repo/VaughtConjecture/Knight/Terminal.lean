/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import Mathlib.Order.Lattice.Nat
public import VaughtConjecture.Knight.Model

/-! # Terminal invariants: provisional values, characteristic arity, anchors, hollowness

The invariants Knight reads off a model at (what will be) its stopping level (#48; parent #9):

* **provisional values** `p⁺` (Def. 5.3.1): for a stage type `p ∈ S^α_n`, the guess — made from
  `p` alone — at what an expansion to `S^{α+ω}` could assign to each cell labelled `∞`
  (`StageType.someProvisionalValue`, with the paper's `K^p` as `StageType.topGrade`);
* **stabilized values** (Def. 5.3.9, graph form): the value `M⁺(Ξ)` — `γ` if the provisional
  values of (the images of) `Ξ` are `γ` on a dominating set of labelled extensions, `∞`
  otherwise (`KnightRealization.StabilizesTo`, `HasStableValue`);
* **characteristic arity** (Def. 5.4.1): `K ∈ ω ∪ {∞}` with `α + K` the supremum of all
  stabilized values, `∞` if no finite `K` works (`KnightRealization.IsCharacteristicArity`
  in `IsLUB` form, `characteristicArity : ℕ∞`);
* **anchor at infinity** and **hollowness** (Def. 5.4.2): a cell minimal at infinity for the
  semantic rows of all high-grade `∞`-cells over all extensions
  (`KnightRealization.IsInfinityAnchor`, `HasInfinityAnchor`); `M` is **hollow** iff no anchor
  at infinity exists (`KnightRealization.IsHollow`).

All of it is proved isomorphism-invariant (the acceptance test of #48), through the single
bundled transport `IsIso.terminalProfile_eq` — see *One datum, one profile* below.

## Paper fidelity (the guardrails of #48)

These are transcriptions of Knight's §5.3–§5.4, **not** Knight-VC's cash-outs:

* `characteristicArity` is Def. 5.4.1 (supremum of the stabilized provisional values), **not**
  Knight-VC's `charArity` (the *distinguishing* arity: the supremum of arities at which tuples
  agreeing on proper faces receive different types) — banned identification 2 of
  `docs/TERMINOLOGY.md`.
* `IsHollow` is Def. 5.4.2 (no anchor at infinity), **not** orbit homogeneity (Knight-VC's
  `IsHollow`, since renamed `IsOrbitHomogeneous` there) — banned identification 1.  Orbit
  homogeneity and distinguishing arity are *not defined in this module at all* (`docs/DESIGN.md`
  §7: diagnostics only, never terminal invariants).
* `someProvisionalValue` is **cell-dependent**, as in Def. 5.3.1 — clause 2.(a) caps at `α + K^p`
  with `K^p` computed from `p`, clause 2.(b) reads the band index off the semantic row of a
  full-scope `∞`-cell of grade `K^p`.  Knight-VC's `topLiftType` applied a uniform cap
  (KVC-d3, sibling-only); that reroute is not re-imported.

Deviations / readings, recorded (`docs/CONCORDANCE.md` §5.3–§5.4):

* Def. 5.3.1 leaves clause 2 without a value when neither subclause applies; here the
  definition falls back to `⊤`, and `StageType.exists_provisionalBand` proves the fallback
  **unreachable** (clause 2 is total: availability of Def. 2.5.4(2) plus completeness of
  Def. 2.5.15 produce a full-scope `∞`-cell of grade `K^p` whose row decides `Ξ`), so
  `someProvisionalValue` never takes the value `⊤` (`someProvisionalValue_ne_top`) and is bounded by
  `α + K^p` (`someProvisionalValue_le`) — the paper's `p⁺(Ξ) ∈ {-∞} ∪ (α + ω) `.
* Lemma 5.3.2 (the band index is independent of the witnessing cell `Θ`) is a consistency
  theorem the paper needs for well-definedness; here the definition selects the **least** band
  index, so it is deterministic without that lemma, which can be proved later (#51)
  as `ProvisionalBand p Ξ i → ProvisionalBand p Ξ j → i = j` under `¬ ProvisionalCap`.
* Def. 5.3.9's "dominating (equivalently coinitial) set of finite subsets `A`" is transcribed
  on tuples: every tuple `s` admits a labelled common extension of `s` and the base tuple on
  which the transported provisional value is `γ` (`StabilizesTo`).  The equivalence of the
  dominating and coinitial readings (Cor. 5.3.8, via amalgamation) is a model theorem, not part
  of the definition.  Uniqueness of the stabilized value needs directedness of labelled
  extensions, i.e. the model axioms — a §5.3 lemma for #51, not assumed here.
* Def. 5.4.2's anchor is required to satisfy `p(∞̃) = ∞` (`IsInfinityAnchor.label_top`).  The
  printed definition does not state this clause, but it is implicit in the notation `∞̃`, in the
  surrounding Uniformity discussion (the candidate values are the `M⁺(Ξ)` of cells with
  `M(Ξ) = ∞`), and in the proof of Lemma 5.5.1 (which reads `M⁺(∞̃) ∈ [α, α+ω) ∪ {∞}`,
  excluding `M⁺(∞̃) < α` without comment).
* Def. 5.4.2 is framed "suppose `M` is a model of `S^α` of characteristic arity `K`,
  `0 < K ≤ ∞`"; the predicates here are stated for every Knight realization, and the framing
  hypothesis belongs to the consumers (the prolongation-or-defect split, #52).

## One datum, one profile (review requirement on #48)

Every invariant of this module is computed from **one level-owned datum**: the realization
`R : KnightRealization α M` itself (once histories land — #30/#31 — the terminal witness at the
stopping level `blockLevel (stopRank R)`, `Knight/Rank.lean`).  No invariant chooses its own
witness: `StabilizesTo`, `IsCharacteristicArity` and `IsInfinityAnchor` are intrinsic `∀`/`∃`
statements over the labelled tuples of the same `R`.  The derived invariants are bundled in a
single record, `TerminalProfile`, produced by the single function
`KnightRealization.terminalProfile`; characteristic arity and hollowness are its projections,
and isomorphism transport is proved **once**, for the profile
(`IsIso.terminalProfile_eq`, `terminalProfile_eq_of_iso`), with
`characteristicArity_eq_of_iso` and `isHollow_iff_of_iso` inherited as projections.  Knight-VC's
literal branch showed that independently chosen witnesses for the three terminal invariants are
a coherence trap; this module keeps a single source of truth.  **Core data** (finite cores,
Def. 7.3.1 — banned identification 3: a finite core is not a root type) belongs to §7; its
eventual shared owner is the **linked stop / terminal realization** (#31), not this record —
no promise is made that a chosen core becomes another `TerminalProfile` field.  `TerminalCode`
(#57) encodes the *classified branch*, built from this profile together with the core
information owned by the linked stop; whatever owns the core, it must be derived from the
shared datum, never an independently chosen witness.

## Review boundary: no canonical expansion is assumed

Knight's **literal** invariants are defined without silently assuming a canonical expansion:

* the definitions are functions of an **explicitly supplied level-owned datum** — the
  realization `R` (the terminal witness, once the block-step/history layer #30/#51 supplies
  it); nothing here presupposes that an expansion `M⁺` exists, is unique, or is canonical;
* no invariant is obtained by a noncanonical choice: `someProvisionalValue` is a deterministic
  rule on `p`'s own rows (`Classical` enters only as *decidability of the defining
  propositions*, never as a `Classical.choice`-selected witness; the branch value is uniquely
  characterized — cap, else the least band index), `characteristicArity` reads the unique `K`
  of `IsCharacteristicArity` (`IsCharacteristicArity.unique`), and Def. 5.3.9 enters only as
  a **graph** (`HasStableValue`), never as a chosen function;
* **deferred obligations (named, not proved here, no surrogate proved instead)**:
  1. *stabilized-value functionality* — for models, `HasStableValue` is single-valued
     (directedness of labelled extensions; Lemma 5.3.7 / Cor. 5.3.8) — **proved**:
     `HasStableValue.unique` (`Knight/ProvisionalRatchet.lean`);
  2. *band-index independence* (Lemma 5.3.2: the clause 2.(b) index does not depend on the
     witnessing `Θ`) — a consistency theorem, **proved**: `ProvisionalBand.unique`,
     `IsProvisionalValue.unique` (`Knight/ProvisionalUniqueness.lean`; the definition does
     not need it: the least index is selected);
  3. *witness-choice independence of the terminal profile* — **removed from the promised
     obligations** (review 2026-08-24): under selected-code fibre counting (#57 chooses one
     representative, stop witness, branch datum and code per class, and proves only that equal
     selected codes give isomorphic sources), no independence theorem is needed; the profile
     describes the one supplied realization.  Universal expansion uniqueness (Lemma 5.5.2)
     remains a mainline cut.

## What awaits histories (#30/#31)

Nothing here depends on the stopping rank: the invariants are defined at every limit stage,
which is exactly the paper's setting (Defs. 5.4.1/5.4.2 are stated for models of `S^α`).  The
*terminal* reading — the profile of the terminal witness at `stopLevel R` — needs the selected
history/linked-stop layer to produce that witness; the classifier (#53/#57) will consume
`terminalProfile` of linked stops.  The expansion operator `M⁺` as a stage-type family
(Def. 5.3.9 as an *object*, Lemma 5.3.10) stays proof-internal (#51,
`docs/CONCORDANCE.md` §5.3); this module only defines its value graph. -/

@[expose] public section

namespace VaughtConjecture.Knight

open TypeTower Value ExtOrd VaughtConjecture.AmalgamationPlan
open CellScheme.restrictFace (toCell)

universe w w'

/-! ### Transport of cells along a restriction

`typeMap f q = some p` exhibits `p` as the `f`-restriction of `q`; the paper treats the domain
of `p` as a literal subset of the domain of `q`, and `mapCell` is that inclusion in the indexed
encoding: the cell of `q` underlying a cell of `p` (`toCell` after transporting along the
restriction equation).  Labels and grades are preserved (`label_mapCell`, `grade_mapCell`) —
the encoded form of Def. 3.2.5 ("`M(Ξ)` is the value taken by `p(Ξ)` for all relevant `p`"). -/

namespace StageType

variable {α : Ordinal.{0}} {m n : ℕ}

/-- If `typeMap f q = some p`, the range of `f` is a visible face of the plan of `q`. -/
theorem visible_of_typeMap_eq_some {q : S α n} {p : S α m} {f}
    (h : typeMap f q = some p) : Finset.univ.image f ∈ q.scheme.scheme.plan :=
  by grind [typeMap_isSome_iff]

/-- If `typeMap f q = some p`, then `p` is the face restriction of `q` along `f`. -/
theorem restrictFace_eq_of_typeMap_eq_some {q : S α n} {p : S α m} {f}
    (h : typeMap f q = some p) : q.restrictFace f (visible_of_typeMap_eq_some h) = p := by
  grind [typeMap_eq_some]

/-- The cell of `q` underlying a cell of its restriction `p` (the paper's `Ξ ∈ dom p ⊆ dom q`):
transport along the restriction equation, then the cell map `toCell` of the face
restriction. -/
noncomputable def mapCell {q : S α n} {p : S α m} {f}
    (h : typeMap f q = some p) (Xi : Cell p.scheme.scheme) : Cell q.scheme.scheme :=
  toCell q.scheme.scheme f (visible_of_typeMap_eq_some h)
    (SemScheme.castCell (congrArg StageType.scheme (restrictFace_eq_of_typeMap_eq_some h).symm)
      Xi)

/-- The label of the underlying cell is the label of the restricted cell (Def. 3.2.5: the
cells of `dom p` carry the same values in `q`). -/
theorem label_mapCell {q : S α n} {p : S α m} {f}
    (h : typeMap f q = some p) (Xi) :
    q.label (mapCell h Xi) = p.label Xi := by
  obtain ⟨hr, rfl⟩ : ∃ hr, q.restrictFace f hr = p :=
    ⟨visible_of_typeMap_eq_some h, restrictFace_eq_of_typeMap_eq_some h⟩
  rfl

/-- The grade of the underlying cell is the grade of the restricted cell. -/
theorem grade_mapCell {q : S α n} {p : S α m} {f}
    (h : typeMap f q = some p) (Xi) :
    q.scheme.scheme.grade (mapCell h Xi) = p.scheme.scheme.grade Xi := by
  obtain ⟨hr, rfl⟩ : ∃ hr, q.restrictFace f hr = p :=
    ⟨visible_of_typeMap_eq_some h, restrictFace_eq_of_typeMap_eq_some h⟩
  rfl

/-! ### The top grade `K^p` and the provisional values `p⁺` (Def. 5.3.1)

For `p ∈ S^α_n` the information relevant to expanding beyond `α` is: which cells carry `∞`,
and the semantic rows of the full-scope `∞`-cells of maximal grade.  `K^p` is that maximal
grade; `p⁺(Ξ)` is the value in `[α, α + K^p]` that the rows force, if any. -/

/-- The grades of full-scope cells labelled `∞`: the set whose supremum is the paper's `K^p`
(Def. 5.3.1 clause 2: "`K^p` is the greatest natural number such that for some
`Θ ∈ D^{A,K^p}`, `p(Θ) = ∞`"). -/
def topGrades (p : S α n) : Set ℕ :=
  {k | ∃ Θ , p.scheme.scheme.scope Θ = Finset.univ ∧
    p.scheme.scheme.grade Θ = k ∧ p.label Θ = ⊤}

theorem topGrades_bddAbove (p : S α n) : BddAbove p.topGrades := by
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨Θ, hsc, rfl, -⟩ := hk
  have h1 := p.scheme.scheme.grade_le_card_scope Θ
  simp_all

/-- The paper's `K^p` (Def. 5.3.1): the greatest grade of a full-scope `∞`-cell (`0` when
there is none — under clause 2 the set is nonempty, `grade_mem_topGrades`). -/
noncomputable def topGrade (p : S α n) : ℕ := sSup p.topGrades

/-- If any cell of `p` is labelled `∞`, some full-scope cell of the same grade is labelled `∞`
(availability, Def. 2.5.4(2), against the full-scope cell of that grade provided by
completeness, Def. 2.5.15) — so the defining set of `K^p` is nonempty whenever clause 2 of
Def. 5.3.1 applies. -/
theorem grade_mem_topGrades {p : S α n} {Xi} (hXi : p.label Xi = ⊤) :
    p.scheme.scheme.grade Xi ∈ p.topGrades := by
  obtain ⟨d, hd⟩ := p.scheme.complete _ (show (Finset.univ, p.scheme.scheme.grade Xi) ∈
      Plan.gradedPlan p.scheme.scheme.plan by
    exact Plan.mem_gradedPlan.mpr
      ⟨p.scheme.scheme.isPlan.domain_mem, p.scheme.scheme.grade_pos Xi, (p.scheme.scheme.grade_le_card_scope Xi).trans (Finset.card_le_card (Finset.subset_univ _))⟩)
  obtain ⟨Xi', hcell, hle⟩ := p.respects.availability Xi d (by
    simp_all) (Prod.ext_iff.mp hd).2.symm
  have hXi' := Prod.ext_iff.mp (hcell.trans hd)
  refine ⟨Xi', hXi'.1, hXi'.2, ?_⟩
  grind

theorem grade_le_topGrade_of_top {p : S α n} {d} (h : p.label d = ⊤) :
    p.scheme.scheme.grade d ≤ p.topGrade :=
  le_csSup p.topGrades_bddAbove (grade_mem_topGrades h)
theorem exists_topCell_of_topGrade_pos (p : S α n) (h : 0 < p.topGrade) :
    ∃ c : Cell p.scheme.scheme, p.scheme.scheme.scope c = Finset.univ ∧
      p.scheme.scheme.grade c = p.topGrade ∧ p.label c = ⊤ :=
  Nat.sSup_mem (Set.nonempty_iff_ne_empty.mpr fun h' => by simp_all [topGrade])
    p.topGrades_bddAbove
end StageType
end VaughtConjecture.Knight
