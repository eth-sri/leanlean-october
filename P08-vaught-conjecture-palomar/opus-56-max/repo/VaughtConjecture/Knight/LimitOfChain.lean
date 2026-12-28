/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.ReductModel
public import VaughtConjecture.Knight.ModelMap

/-! # Limits of coherent chains under strict reduction (#46 bounded probe)

The bounded strict-reduction limit probe of #46.  The rebuild's reduction (`Knight/Reduction`)
fixes the scheme and all rows and strictly truncates the finitely many labels (`truncExt α`:
ordinals `≥ α` become `⊤`, ordinals `< α` are kept).  For a coherent chain this forces
**finite-stage stabilization**: a cell label that is ever not `⊤` is strictly below its stage
bound, hence literally constant from there on (`ExtOrd.IsTruncChain.eq_of_ne_top`); schemes are
finite, so past a single index (`stabIndex`) the whole chain of types is constant modulo the
stage bound.  The probe's decisive observation is that "modulo the stage bound" is a triviality
here: a stage type strictly bounded at `γ` **is** a stage type at every `δ ≥ γ`
(`StageType.castLE` — same scheme, same labels, same `respects` proof; only the strict bound
weakens), and reduction of such a lift is again a lift (`reduceType_castLE`,
by `truncExt_id_of_bound`).  So the limit of a coherent chain is `castLE` of one sufficiently
high stage, its `RespectsSemantics` proof is **definitionally** the proof at that stage
(`limitOfChain_label` is `rfl`), and no semantic inverse-limit argument occurs anywhere.
**The #46 stop condition does not fire.**

Contents:

* `StageType.castLE` and its laws (`reduceType_castLE`: reduction of a lift is a lift);
* `ExtOrd.IsTruncChain` / `ExtOrd.limitOfTruncChain` — the limit of a coherent label chain
  (the eventual constant if the chain is ever not `⊤`, else `⊤`), with the exact reduct
  equation `truncExt (c i) (lim v) = v i` and the strict bound at every upper stage;
* `StageType.IsReduceChain` / `StageType.limitOfChain` — the limit of a coherent chain of
  stage types at an upper bound `δ` of the stages, with `reduceType_limitOfChain`
  (**reductions equal the chain entries**) and cofinal-reduction injectivity
  (`eq_of_forall_reduceType_eq`: the limit is canonical when the stages are cofinal in `δ` —
  finite label arithmetic, unrelated to uniqueness of prolongations, which stays avoided);
* `KnightRealization.IsReductChain` / `KnightRealization.limitOfChain` — the fixed-carrier
  limit of a coherent chain of realizations under literal reduct equations (the shape every
  certified link normalizes to, `prolongsToIn_isModelClass_iff_on` via `IsModel.map`), with
  `reduct_limitOfChain`: lower reducts of the limit **equal** the chain entries;
* modelhood at the limit (`IsModel.limitOfChain`): if every chain entry is a model and the
  stages are cofinal in `δ`, the limit is a model of `S^δ`.  Every clause of Def. 3.2.1 is a
  bounded request — it mentions one tuple and finitely many cells — so it is served by
  choosing one sufficiently high stage and transporting the witness: consistency and the
  request families ride on the reduct equations plus `truncExt` arithmetic
  (`truncExt_eq_bot_iff` for the `−∞`-pattern, `γ + ω ≤ c i` for uniformity,
  inflationarity for dominance); cofinality supplies the stage for the ordinal-parameter
  clauses and for the `−∞`-pattern's label-fixing stage.

Only ω-indexed chains are treated: the #46 outer limit is a *countable*-cofinal assembly, and
every countable `LimitStage` has cofinality `ω`, so an ω-subchain always exists; the bounded probe
does not need a general chain index. -/

@[expose] public section

namespace VaughtConjecture.Knight

open Value ExtOrd TypeTower

universe w

/-! ### Stage weakening of stage types -/

namespace StageType

variable {α β γ : Ordinal.{0}} {n : ℕ}

/-- **Stage weakening**: a stage type strictly bounded at `α` is literally one at every
`β ≥ α` — same scheme, same labels, same respect proof; only the strict label bound weakens.
(Not a section of anything by fiat: `reduceType_castLE` proves reduction undoes it.) -/
def castLE (h : α ≤ β) (t : S α n) : S β n where
  scheme := t.scheme
  label := t.label
  label_bound d := (t.label_bound d).imp (fun hlt => hlt.trans_le (ofOrd_le_ofOrd.mpr h)) id
  respects := t.respects

/-- **Reduction undoes stage weakening**: reducing the lift of `t : S α n` to any intermediate
limit stage `β` with `α ≤ β ≤ γ` is again the lift of `t` — the labels are already strictly
bounded at `α` (`truncExt_id_of_bound`).  At `β = α` this is a one-sided inverse:
`reduceType ∘ castLE = id`. -/
theorem reduceType_castLE (hβ hαβ hαγ)
    (hβγ : β ≤ γ) (t : S α n) :
    reduceType hβ hβγ (castLE hαγ t) = castLE hαβ t :=
  StageType.ext rfl (heq_of_eq (funext fun d =>
    truncExt_id_of_bound ((t.label_bound d).imp
      (fun hlt => hlt.trans_le (ofOrd_le_ofOrd.mpr hαβ)) id)))

end StageType

/-! ### Cell transport calculus -/

namespace StageType

variable {α : Ordinal.{0}} {n : ℕ}

/-- Reading a stage-type equality at one cell (the pointwise inverse of
`ext_of_scheme_label`). -/
theorem label_congr {t₁ t₂ : S α n} (h : t₁ = t₂) (d) :
    t₁.label d = t₂.label (SemScheme.castCell (congrArg StageType.scheme h) d) := by
  aesop

/-- `HEq`-free extensionality: two stage types are equal when their schemes are equal and
their labels agree across the cell transport. -/
theorem ext_of_scheme_label {t₁ t₂ : S α n} (hs)
    (hl : ∀ d : Cell t₁.scheme.scheme, t₁.label d = t₂.label (SemScheme.castCell hs d)) :
    t₁ = t₂ := by
  obtain ⟨X₁⟩ := t₁
  obtain ⟨X₂⟩ := t₂
  change X₁ = X₂ at hs
  aesop

end StageType

/-! ### Limits of coherent label chains -/

namespace ExtOrd

/-- **Coherence of a label chain** along the stage sequence `c` under strict truncation
(Def. 3.1.2 at a single cell): every entry is the truncation of every later entry. -/
def IsTruncChain (c : ℕ → Ordinal.{0}) (v : ℕ → ExtOrd) : Prop :=
  ∀ ⦃i j ⦄, i ≤ j → v i = truncExt (c i) (v j)

variable {c : ℕ → Ordinal.{0}} {v : ℕ → ExtOrd}

/-- **Finite-stage stabilization at one cell**: an entry that is not `⊤` is strictly below its
stage bound, so strict truncation fixes it — every later entry equals it. -/
theorem IsTruncChain.eq_of_ne_top (hv : IsTruncChain c v) {i j : ℕ} (hij : i ≤ j)
    (hi : v i ≠ ⊤) : v j = v i := by
  have h := hv hij
  have hlt : v j < ofOrd (c i) := by
    by_contra hle
    exact hi (h.trans (truncExt_eq_top_of_ge (not_lt.mp hle)))
  rw [h, truncExt_id_of_lt hlt]

/-- **Cofinal truncation-injectivity**: two labels strictly bounded at `δ` with equal
truncations at stages cofinal in `δ` are equal.  Finite label arithmetic, not an
inverse-limit argument. -/
theorem eq_of_forall_truncExt_eq {x y : ExtOrd} {δ : Ordinal.{0}} {c : ℕ → Ordinal.{0}}
    (hcof : ∀ γ : Ordinal.{0}, γ < δ → ∃ i, γ < c i)
    (hx : x < ofOrd δ ∨ x = ⊤) (hy : y < ofOrd δ ∨ y = ⊤)
    (h : ∀ i, truncExt (c i) x = truncExt (c i) y) : x = y := by
  have key : ∀ {z : ExtOrd}, z < ofOrd δ → ∃ i, z < ofOrd (c i) := by
    intro z hz
    rcases ExtOrd.cases z with rfl | rfl | ⟨β, rfl⟩
    · exact ⟨0, bot_lt_ofOrd _⟩
    · exact absurd hz (not_lt.mpr le_top)
    · obtain ⟨i, hi⟩ := hcof β (ofOrd_lt_ofOrd.mp hz)
      exact ⟨i, ofOrd_lt_ofOrd.mpr hi⟩
  rcases hx with hx | rfl
  · obtain ⟨i, hi⟩ := key hx
    have hxi := h i
    rw [truncExt_id_of_lt hi] at hxi
    rcases lt_or_ge y (ofOrd (c i)) with hyi | hyi
    · rwa [truncExt_id_of_lt hyi] at hxi
    · rw [truncExt_eq_top_of_ge hyi] at hxi
      exact absurd (hxi ▸ hi) not_top_lt
  · rcases hy with hy | rfl
    · obtain ⟨i, hi⟩ := key hy
      have hyi := h i
      rw [truncExt_top, truncExt_id_of_lt hi] at hyi
      exact hyi
    · rfl

end ExtOrd

/-! ### Limits of coherent chains of stage types -/

namespace StageType

variable {n : ℕ} {c : ℕ → LimitStage}

/-- A monotone sequence of limit stages, read at the underlying ordinals. -/
theorem stage_le (hc : Monotone c) {i j} (h : i ≤ j) : (c i).1 ≤ (c j).1 := hc h

variable {p : ∀ i, S (c i).1 n} {hc : Monotone c}

/-- **Coherence of a chain of stage types under strict reduction** along the monotone limit
stages `c`: every entry is the vertical reduction of every later entry (Knight's
`S^{ι_{α,β}}`-compatibility, Def. 5.1.1 shape). -/
def IsReduceChain (hc : Monotone c) (p : ∀ i, S (c i).1 n) : Prop :=
  ∀ ⦃i j ⦄ (h ), reduceType (by grind) (stage_le hc h) (p j) = p i

/-- Reduction fixes schemes, so the schemes of a coherent chain are all equal. -/
theorem IsReduceChain.scheme_eq (hp : IsReduceChain hc p) {i j} (h : i ≤ j) :
    (p j).scheme = (p i).scheme :=
  congrArg StageType.scheme (hp h)

/-- A cell of the base entry, transported to stage `i` of the chain. -/
noncomputable def IsReduceChain.cell (hp : IsReduceChain hc p) (i)
    (d : Cell (p 0).scheme.scheme) : Cell (p i).scheme.scheme :=
  SemScheme.castCell (hp.scheme_eq i.zero_le).symm d

/-- The label chain of one transported cell is a coherent label chain. -/
theorem IsReduceChain.isTruncChain (hp : IsReduceChain hc p) (d) :
    ExtOrd.IsTruncChain (fun i => (c i).1) fun i => (p i).label (hp.cell i d) := fun i j hij => (label_congr (hp hij) (hp.cell j d)).symm

open Classical in
/-- A stage index past which every cell's label chain has stabilised: for each of the finitely
many cells, an index witnessing a non-`⊤` value if there is one (the chain is constant from
there on), joined over the cells. -/
noncomputable def IsReduceChain.stabIndex (hp : IsReduceChain hc p) : ℕ :=
  Finset.univ.sup fun d : Cell _ =>
    if h : ∃ i, (p i).label (hp.cell i d) ≠ ⊤ then h.choose else 0

/-- Past `stabIndex`, every cell's label agrees with its value at `stabIndex`. -/
theorem IsReduceChain.label_stab (hp : IsReduceChain hc p) (d)
    {j} (hj : hp.stabIndex ≤ j) :
    (p j).label (hp.cell j d) = (p hp.stabIndex).label (hp.cell hp.stabIndex d) := by
  classical
  have hvc := hp.isTruncChain d
  by_cases hex : ∃ i, (p i).label (hp.cell i d) ≠ ⊤
  · have hle : hex.choose ≤ hp.stabIndex := by
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ d))
      grind
    have h1 := hvc.eq_of_ne_top hle hex.choose_spec
    have h2 := hvc.eq_of_ne_top (hle.trans hj) hex.choose_spec
    grind
  grind

/-- **Finite-stage stabilization**: past `stabIndex`, the chain is literally constant modulo
stage weakening. -/
theorem IsReduceChain.eq_castLE_stab (hp : IsReduceChain hc p) {j : ℕ}
    (hj : hp.stabIndex ≤ j) :
    p j = castLE (stage_le hc hj) (p hp.stabIndex) := by
  refine ext_of_scheme_label (hp.scheme_eq hj) fun d => ?_
  exact hp.label_stab (SemScheme.castCell (hp.scheme_eq (Nat.zero_le j)) d) hj

/-- **The limit of a coherent chain of stage types** at an upper bound `δ` of the stages: the
stabilized entry, stage-weakened to `δ`.  Its scheme, labels and — decisively — its
`RespectsSemantics` proof are **literally** those of the sufficiently high stage
`p stabIndex` (`limitOfChain_scheme`, `limitOfChain_label` are `rfl`): respect is inherited
by finite-stage stabilization, and the #46 stop condition does not fire. -/
noncomputable def limitOfChain (hp : IsReduceChain hc p) (δ)
    (hδ : ∀ i, c i ≤ δ) : S δ.1 n :=
  castLE (hδ hp.stabIndex) (p hp.stabIndex)

theorem limitOfChain_def (hp : IsReduceChain hc p) (δ hδ) :
    limitOfChain hp δ hδ = castLE (hδ hp.stabIndex) (p hp.stabIndex) := rfl

/-- **Lower reductions of the limit equal the chain entries** — the acceptance equation
("reductions equal stages"). -/
theorem reduceType_limitOfChain (hp : IsReduceChain hc p) (δ hδ i) :
    reduceType (c i).2 (hδ i) (limitOfChain hp δ hδ) = p i := by
  rcases le_total i hp.stabIndex with hii | hii
  · aesop
  rw [hp.eq_castLE_stab hii, limitOfChain_def]
  grind [reduceType_castLE]

/-- The limit's scheme equals the scheme of every chain entry. -/
theorem limitOfChain_scheme_eq (hp : IsReduceChain hc p) (δ hδ i) : (limitOfChain hp δ hδ).scheme = (p i).scheme :=
  congrArg StageType.scheme (reduceType_limitOfChain hp δ hδ i)

/-- **Cofinal-reduction injectivity**: two stage-`δ` types with equal reductions at a chain of
stages cofinal in `δ` are equal (schemes are fixed by reduction; labels by
`ExtOrd.eq_of_forall_truncExt_eq`).  This makes the limit canonical under cofinality.  It is
finite label arithmetic — in particular *not* Knight's uniqueness of expansions (Lemma 5.5.2),
which stays avoided. -/
theorem eq_of_forall_reduceType_eq {δ : LimitStage} {q₁ q₂ : S δ.1 n}
    (hδ : ∀ i, c i ≤ δ) (hcof : ∀ γ : Ordinal.{0}, γ < δ.1 → ∃ i, γ < (c i).1)
    (h : ∀ i, reduceType (c i).2 (hδ i) q₁ = reduceType (c i).2 (hδ i) q₂) : q₁ = q₂ := by
  have hs0 := congrArg StageType.scheme (h 0)
  have hs : q₁.scheme = q₂.scheme := hs0
  refine ext_of_scheme_label hs fun d => ?_
  refine ExtOrd.eq_of_forall_truncExt_eq (c := fun i => (c i).1) hcof (q₁.label_bound d)
    (q₂.label_bound (SemScheme.castCell hs d)) fun i => ?_
  have hli := label_congr (h i) d
  exact hli

end StageType

/-! ### Limits of coherent fixed-carrier chains of realizations -/

namespace KnightRealization

variable {M : Type w} {c : ℕ → LimitStage} {hc : Monotone c}

/-- **A coherent fixed-carrier chain of realizations** under literal reduct equations: every
entry is the reduct of every later entry, on one carrier `M`.  This is the shape every chain
of certified links normalizes to (`prolongsToIn_isModelClass_iff_on`, via `IsModel.map`). -/
def IsReductChain (hc : Monotone c) (R : ∀ i, KnightRealization (c i) M) : Prop :=
  ∀ ⦃i j : ℕ⦄ (h : i ≤ j), (R j).reduct (hc h) = R i

variable {R : ∀ i, KnightRealization (c i) M}

theorem IsReductChain.eval_eq (hR : IsReductChain hc R) {i j} (h) {n}
    (t : Fin n ↪ M) :
    (R i).eval t = ((R j).eval t).map (reduceType (c i).2 (StageType.stage_le hc h)) := by
  rw [← hR h]; rfl

/-- Definedness is constant along a coherent chain. -/
theorem IsReductChain.exists_eval_eq_some_iff (hR : IsReductChain hc R) {n}
    (t : Fin n ↪ M) (i j) :
    (∃ q, (R i).eval t = some q) ↔ ∃ q, (R j).eval t = some q := by
  have key : ∀ {a b }, a ≤ b → (∃ q, (R b).eval t = some q) →
      ∃ q, (R a).eval t = some q := by
    intro a b hab h
    obtain ⟨q, hq⟩ := h
    exact ⟨reduceType _ _ q,
      by rw [hR.eval_eq hab t, hq]; rfl⟩
  have key2 : ∀ {a b }, a ≤ b → (∃ q, (R a).eval t = some q) →
      ∃ q, (R b).eval t = some q := by
    intro a b hab h
    obtain ⟨q, hq⟩ := h
    have heq := hR.eval_eq hab t
    rw [hq] at heq
    cases hcase : (R b).eval t with
    | none => rw [hcase] at heq; exact absurd heq (Option.some_ne_none q)
    | some => simp
  rcases le_total i j
  all_goals grind

theorem IsReductChain.forall_exists_of_eval_eq_some (hR : IsReductChain hc R) {n t i} {q : S _ n} (hq : (R i).eval t = some q) :
    ∀ j, ∃ q', (R j).eval t = some q' :=
  fun j => (hR.exists_eval_eq_some_iff t i j).mp (by aesop)

/-- The stage-type chain of one everywhere-defined tuple is a coherent chain. -/
theorem IsReductChain.isReduceChain_choose (hR : IsReductChain hc R) {n t} (ht : ∀ i, ∃ q : S _ n, (R i).eval t = some q) :
    StageType.IsReduceChain hc fun i => (ht i).choose := by
  intro i j hij
  have h := hR.eval_eq hij t
  grind

open Classical in
/-- **The limit of a coherent fixed-carrier chain of realizations**: on each tuple, `none` if
the chain is (equivalently: anywhere) undefined there, else the limit of the stage-type chain
of its labels (`StageType.limitOfChain`). -/
noncomputable def limitOfChain (hc) (R : ∀ i, KnightRealization (c i) M)
    (hR : IsReductChain hc R) (δ) (hδ : ∀ i, c i ≤ δ) :
    KnightRealization δ M where
  eval {n} t :=
    if ht : ∀ i, ∃ q : S _ n, (R i).eval t = some q then
      some (StageType.limitOfChain (hR.isReduceChain_choose ht) δ hδ)
    else none

theorem limitOfChain_eval_pos (hR δ hδ) {n t}
    (ht : ∀ i, ∃ q : S _ n, (R i).eval t = some q) :
    (limitOfChain hc R hR δ hδ).eval t
      = some (StageType.limitOfChain (hR.isReduceChain_choose ht) δ hδ) :=
  dite_eq_left ht

theorem limitOfChain_eval_neg (hR δ hδ) {n t}
    (ht : ¬ ∀ i, ∃ q : S _ n, (R i).eval t = some q) :
    (limitOfChain hc R hR δ hδ).eval t = none :=
  dite_eq_right ht

/-- **Lower reducts of the limit equal the chain entries literally** — the acceptance test of
the probe ("the union is a model; reductions equal stages", equation half). -/
theorem reduct_limitOfChain (hR δ hδ i) :
    (limitOfChain hc R hR δ hδ).reduct (hδ i) = R i := by
  refine Realization.ext fun {n} t => ?_
  rw [Realization.reduct_eval]
  by_cases ht : ∀ j, ∃ q , (R j).eval t = some q
  · rw [limitOfChain_eval_pos hR δ hδ ht, (ht i).choose_spec]
    exact congrArg some (StageType.reduceType_limitOfChain _ δ hδ i)
  rw [limitOfChain_eval_neg hR δ hδ ht]
  push Not at ht
  obtain ⟨j, hj⟩ := ht
  cases hcase : (R i).eval t with
  | none => rfl
  | some =>
    exact absurd ((hR.exists_eval_eq_some_iff t i j).mp (by grind)) (not_exists.mpr hj)

/-- Elimination for a label of the limit: the tuple is everywhere defined and the label is the
stage-type limit of its chain. -/
theorem IsReductChain.exists_eq_limit (hR) {δ : LimitStage}
    {hδ n t} {p : S δ.1 n}
    (hp' : (limitOfChain hc R hR δ hδ).eval t = some p) :
    ∃ ht : ∀ j, ∃ q : S _ n, (R j).eval t = some q,
      p = StageType.limitOfChain (hR.isReduceChain_choose ht) δ hδ := by
  grind [limitOfChain_eval_pos, limitOfChain_eval_neg]

/-! ### Def. 3.2.1 at the limit, clause by clause -/

/-- **Exact parent consistency passes to the limit** (clause (2)): on a visible face the two
labels have equal reductions at every stage — the chain's consistency plus
`typeMap_reduceType_comm` — hence are equal by cofinal-reduction injectivity; on an invisible
face both sides are undefined (visibility reads the scheme, which the whole chain shares). -/
theorem IsReductChain.isExactParentConsistent_limit (hR)
    (hcons : ∀ i, (R i).IsExactParentConsistent) (δ) (hδ)
    (hcof : ∀ γ : Ordinal.{0}, γ < δ.1 → ∃ i, γ < (c i).1) :
    (limitOfChain hc R hR δ hδ).IsExactParentConsistent := by
  intro m n t q f hq
  obtain ⟨ht, rfl⟩ := hR.exists_eq_limit hq
  set L := StageType.limitOfChain _ δ hδ
  change (limitOfChain hc R hR δ hδ).eval _ = typeMap f L
  by_cases hvis : Finset.univ.image f ∈ L.scheme.scheme.plan
  · -- the face is visible at every stage
    have hvis_j := fun j =>
      StageType.limitOfChain_scheme_eq _ δ hδ j ▸ hvis
    have htf j : ∃ q' : S (c j).1 m, (R j).eval (f.trans t) = some q' := by
      refine ⟨((ht j).choose).restrictFace f (hvis_j j), ?_⟩
      rw [hcons j t _ f (ht j).choose_spec]
      exact typeMap_eq_some f _ (hvis_j j)
    rw [limitOfChain_eval_pos hR δ hδ htf, typeMap_eq_some f L hvis]
    refine congrArg some (StageType.eq_of_forall_reduceType_eq hδ hcof fun i => ?_)
    rw [StageType.reduceType_limitOfChain]
    -- compute the reduction of the restriction through `typeMap_reduceType_comm`
    have h1 := typeMap_reduceType_comm (by grind) (hδ i) f L
    rw [StageType.reduceType_limitOfChain,
      typeMap_eq_some f L hvis] at h1
    have h4 : (htf i).choose = (ht i).choose.restrictFace f (hvis_j i) := by
      have hcomb := (htf i).choose_spec.symm.trans (hcons i t _ f (ht i).choose_spec)
      exact Option.some_inj.mp (by simp_all [typeMap_eq_some])
    grind [typeMap_eq_some]
  · -- the face is invisible at every stage
    rw [typeMap_eq_none f L hvis]
    refine limitOfChain_eval_neg hR δ hδ fun hall => ?_
    obtain := hall 0
    have h0 := hcons 0 t _ f (ht 0).choose_spec
    exact hvis
      ((StageType.limitOfChain_scheme_eq (hR.isReduceChain_choose ht) δ hδ 0).symm ▸ by
      by_contra hno
      simp_all [typeMap_eq_none])

/-- **Initial-segment covering passes to the limit** (clause (3)): the covering witness of any
one stage is everywhere defined, hence defined at the limit. -/
theorem IsReductChain.isInitialSegmentCovering_limit (hR)
    (hcov : (R 0).IsInitialSegmentCovering) (δ hδ) :
    (limitOfChain hc R hR δ hδ).IsInitialSegmentCovering := by
  intro n t
  obtain ⟨k, s, hst, hsome⟩ := hcov t
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨k, s, hst, ?_⟩
  rw [limitOfChain_eval_pos hR δ hδ (hR.forall_exists_of_eval_eq_some hq)]
  rfl

/-- **Realized families lift to the limit**: a witness for the tuple `t` at one stage `i`
of the chain is everywhere defined; the limit label of the extended tuple reduces at stage `i`
to the stage-`i` witness, so any family closed under "reduction lands in `U`" is realized at
the limit.  The coface condition is exact parent consistency of the limit. -/
theorem IsReductChain.realizesSome_limit (hR) {δ hδ}
    (hcons : (limitOfChain hc R hR δ hδ).IsExactParentConsistent)
    {n t} {p : S δ.1 n}
    (hpt : (limitOfChain hc R hR δ hδ).eval t = some p) (i)
    {U U'}
    (hU : ∀ q' : S δ.1 _, reduceType (c i).2 (hδ i) q' ∈ U → q' ∈ U')
    (h : (R i).RealizesSome t (reduceType (c i).2 (hδ i) p) U) :
    RealizesSome (limitOfChain hc R hR δ hδ) t p U' := by
  obtain ⟨y, hy, q, hqU, hqc, hq⟩ := h
  have hts :=
    hR.forall_exists_of_eval_eq_some hq
  have hq' :=
    limitOfChain_eval_pos hR δ hδ hts
  have hred : reduceType (by grind) (hδ i)
      (StageType.limitOfChain (hR.isReduceChain_choose hts) δ hδ) = q := by
    rw [StageType.reduceType_limitOfChain]
    grind
  exact ⟨y, hy, StageType.limitOfChain _ δ hδ,
    by grind, isCoface_of_consistent hcons hpt hq', hq'⟩

/-- **Modelhood passes to the limit of a coherent chain of models** whose stages are cofinal
in `δ`: every clause of Def. 3.2.1 is a bounded request — one tuple, finitely many cells, at
most one ordinal parameter — served by choosing a sufficiently high stage of the chain and
transporting its witness up.  Uniformity and dominance pick a stage above `γ` (cofinality);
the `−∞`-pattern picks a stage fixing every label of the source type
(`exists_truncExt_label_id`) so the pattern source transfers verbatim, and reduction
preserves and reflects `⊥` (`truncExt_eq_bot_iff`); generalised saturation is scheme-only and
uses stage `0`. -/
theorem IsModel.limitOfChain (hc : Monotone c) {R : ∀ i, KnightRealization (c i) M}
    (hR : IsReductChain hc R) (hmod : ∀ i, (R i).IsModel) (δ : LimitStage)
    (hδ : ∀ i, c i ≤ δ) (hcof : ∀ γ : Ordinal.{0}, γ < δ.1 → ∃ i, γ < (c i).1) :
    IsModel (KnightRealization.limitOfChain hc R hR δ hδ) := by
  have hcons :=
    hR.isExactParentConsistent_limit (by grind [consistent]) δ hδ hcof
  refine ⟨(hmod 0).nonempty, hcons,
    hR.isInitialSegmentCovering_limit (hmod 0).covering δ hδ, ?_, ?_, ?_⟩
  · -- (4)(a)(i) generalised saturation: scheme-only request, served at stage 0
    intro n t p hp' D hD
    obtain ⟨ht, rfl⟩ := hR.exists_eq_limit hp'
    set L := StageType.limitOfChain (hR.isReduceChain_choose ht) δ hδ with hLdef
    have hred := StageType.reduceType_limitOfChain (hR.isReduceChain_choose ht) δ hδ 0
    have hD0 : ExtendsDomain (reduceType (by grind) (hδ 0) L) D := ⟨hD.visible, hD.restrict⟩
    exact hR.realizesSome_limit hcons (by assumption) 0
      (fun q' hq' => hq') ((hmod 0).genSat t _ (by
      grind) D hD0)
  · -- (4)(b) uniformity: served at a stage above `γ`, where the band `[γ, γ+ω)` is fixed
    intro n t p hp' γ hγ hγδ
    obtain ⟨ht, rfl⟩ := hR.exists_eq_limit hp'
    obtain ⟨i₁, hi₁⟩ := hcof γ hγδ
    have hred := StageType.reduceType_limitOfChain (hR.isReduceChain_choose ht) δ hδ i₁
    refine hR.realizesSome_limit hcons (by assumption) i₁ ?_
      ((hmod i₁).uniformity t _ (by
      grind) γ hγ hi₁)
    rintro q'' ⟨Sig, h1, h2⟩
    have h1' : ofOrd γ ≤ truncExt (c i₁).1 (q''.label Sig) := h1
    have h2' : truncExt (c i₁).1 (q''.label Sig) < ofOrd (γ + Ordinal.omega0) := h2
    have hne : truncExt (c i₁).1 (q''.label Sig) ≠ ⊤ := ne_top_of_lt h2'
    have hlt : q''.label Sig < ofOrd (c i₁).1 := by
      grind [truncExt_eq_top_of_ge]
    rw [truncExt_id_of_lt hlt] at h1' h2'
    exact ⟨Sig, h1', h2'⟩
  · -- (4)(c) high-grade dominance: served at a stage above `γ`; truncation only raises labels
    intro n t p hp' γ hγδ
    obtain ⟨ht, rfl⟩ := hR.exists_eq_limit hp'
    obtain ⟨i₁, hi₁⟩ := hcof γ hγδ
    have hred := StageType.reduceType_limitOfChain (hR.isReduceChain_choose ht) δ hδ i₁
    refine hR.realizesSome_limit hcons (by assumption) i₁ ?_
      ((hmod i₁).highGradeDominance t _ (by
      grind) γ hi₁)
    rintro q'' ⟨Sig, hg, hl⟩
    refine ⟨Sig, hg, ?_⟩
    have hl' : ofOrd γ < truncExt (c i₁).1 (q''.label Sig) := hl
    rcases lt_or_ge (q''.label Sig) (ofOrd (c i₁).1) with hlt | hge
    · grind [truncExt_id_of_lt]
    · exact lt_of_lt_of_le (ofOrd_lt_ofOrd.mpr hi₁) hge

end KnightRealization

end VaughtConjecture.Knight
