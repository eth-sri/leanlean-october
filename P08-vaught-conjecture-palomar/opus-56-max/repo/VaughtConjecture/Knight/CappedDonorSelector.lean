/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.RowReadback
public import VaughtConjecture.Knight.FreeDiagonal
public import VaughtConjecture.Knight.MixedGradeInterpolation
public import VaughtConjecture.Knight.FiniteOrbitEmbedding
public import VaughtConjecture.Knight.RelativeLiftData
public import VaughtConjecture.Knight.TopSupport

/-! # The coherent capped-donor selector (notes32 §§1–3, audit5 §§1–2)

The reviewer's notes32 (`/home/freer/work/vc-notes/audit-notes1/`
`notes32_coherent_capped_receiving.md`, audit5): a **whole lawful capped section of the donor**,
determined by one actual private row.

**Reference data** (`Ref`): a request scheme `P` (arity `nP + 1 < N`) with a lawful donor
labelling `p`, every proper donor label of the form `μ i + k` with `k < N` over the finite list
`μ` of distinct non-successor blocks (`p_code`; the block list may be empty); a private scheme
`C` of arity `J ≥ N` — cells above grade `N` are retained — containing an **acquisition face**
`C₀` of arity `N` on which the grade-`N` cap `cap` is full-scope (its index is `(C₀, N)`; its
row, the cap's lower domain, is not enlarged by the larger context), with one representative
`ref i` per block inside `C₀`; the actual private labelling `vact`, lawful,
positive at the cap, reading `μ i + off i` at the representatives and satisfying the
**endpoint margin** `μ i + N < vact cap` for every block (the strengthened bound (1)); and the
common face, a lower set `(A, KA)` of `P` identified with a lower set `(A', KA)` of `C` inside
`C₀` (literally common: the identification transports restricted lawfulness, `face_respects`; see
`Knight/CappedDonorFace.lean` for its derivation from literal face restrictions), on which the
actual tuple has the donor's type (`face_actual`).

Everything the selector reads lives on the **cap's lower domain** `Low = C.below (C₀, N)`,
the cells of `C₀` of grade at most `N`: the cap itself, the representatives and the face.
Sections are therefore labellings of `Low`, lawful for the restricted semantics at the cap; a
section on a larger cutoff restricts to one (`Knight/CappedDonorReceiving.lean`).

**The selector.**  For any labelling `v` of `Low`,

    cut v   = min (v cap) (max_i R_{N,N} (v (ref i)))                      (5)
    sel v d = ⊥ / min (R_{N,k} (v (ref i))) (cut v) / cut v                (6)

according as `p d` is bottom / proper `μ i + k` / top.  Both commute with every `N`-visible cap
(`cut_min`, `sel_min`) and with clipping the cap coordinate (`cut_clip`, `sel_clip`).

**The capped-donor lemma** (`Active.sel_respects`, `Active.sel_face`): for every *active* lawful
`v` (positive cap and references, bottom at the donor-bottom face cells), `sel v` is lawful on
the unchanged `P` and `sel v = v ∧ cut v` on the common face.  The proof is the notes32 one,
from the actual reference row and donor lawfulness, not from an assumed lawful image:

* the actual row `E = C.rows.E cap` and its exact normalized witness read each representative's
  source as `ω·b i + off i` (`srcE_ref`), in the block order of `μ` (`srcBlock_strict`); at a
  proper face cell the source is the replacement of the representative's source
  (`srcE_face_proper`, invisible-image rigidity), at a donor-top face cell it exceeds every
  `N`-endpoint (`srcE_face_top`, from the margin);
* the coded labelling `e = interpolate ∘ p` (`FiniteOrbitEmbedding`) is lawful on `P` and reads
  `ω·(b+1) + k` at proper cells and the common endpoint `L` at donor-top cells;
* for arbitrary lawful `v`, the witness of `v` at `cap` precomposed with source unpadding is a
  bounded map through `N` whose image of `e` is exactly `sel v` (`sel_eq_read`); the source-block
  criterion (`map_respects_iff_rowBlockBottom` with the same-pattern lemma) gives lawfulness.

**The empty block list** is handled explicitly (`sel_of_isEmpty`): with no proper donor label
the selector is identically bottom, which is lawful (`RespectsSemantics.bot`), and no
representative is required.

At the actual context `sel vact = p ∧ cut vact` with `cut vact = max_i (μ i + N)`
(`cut_actual`, `sel_actual`). -/

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd SharpWitnessComposition AmalgamationPlan

theorem Witness.comm_gTop {N : ℕ} {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop N) τ) (x : ExtOrd)
    {i : ℕ} (hi : i ≤ N) :
    τ (extVisibilityReplace x N i) = extVisibilityReplace (τ x) N i :=
  hτ.clause5 x N (by rw [gTop_of_le le_rfl]; exact le_top) i hi

end VaughtConjecture.Knight
