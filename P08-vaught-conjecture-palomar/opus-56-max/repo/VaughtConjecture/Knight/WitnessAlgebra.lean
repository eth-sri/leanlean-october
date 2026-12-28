/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.VisibilityAlgebra

/-! # Witness algebra before row construction

The five-clause witness, suppressor truncation and capping, the normalized
suppressor and identity, maximum, and exact controller-capped witnesses.
No scheme, installed carrier, catalogue, model, or example is imported.

Declarations retain their names, statements, and proofs (up to lint-only edits)
from `WitnessSplice`, `TwoContextCoupled`, `ControllerPrefixFamily`,
`CappedLocalityRecoding`, and `FreeDiagonal`. Capping keeps its visibility
and controller-grade hypotheses.
Nothing here asserts unrestricted transformation composition.
-/

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd

/-! ## Witnesses -/

/-- The five clauses of Def. 2.3.9 for a suppressor/shifter pair. -/
structure Witness (g : ℕ → ExtOrd) (σ : ExtOrd → ExtOrd) : Prop where
  anti : ∀ n m : ℕ, n < m → g m ≤ g n
  vis : ∀ n : ℕ, g n = extVisibilityReplace (g n) n n
  bot : σ ⊥ = ⊥
  mono : Monotone σ
  clause5 : ∀ (α k), σ α ≤ g k → ∀ i : ℕ, i ≤ k →
    σ (extVisibilityReplace α k i) = extVisibilityReplace (σ α) k i

theorem Witness.transformsTo {D grade g σ}
    (hw : Witness g σ) {f t : D → ExtOrd} (heq : ∀ d, t d = min (σ (f d)) (g (grade d))) :
    TransformsTo grade f t :=
  ⟨g, σ, hw.anti, hw.vis, hw.bot, hw.mono, hw.clause5, heq⟩

/-- The suppressor `⊤` at grades `≤ K`, `⊥` above. -/
noncomputable def gTop (K : ℕ) : ℕ → ExtOrd := fun k => if k ≤ K then ⊤ else ⊥

theorem gTop_of_le {K k} (h : k ≤ K) : gTop K k = ⊤ := ite_eq_left h
theorem gTop_of_gt {K k} (h : K < k) : gTop K k = ⊥ := ite_eq_right (by omega)

theorem witness_id (K) : Witness (gTop K) id where
  anti n m h := by
    grind [gTop, bot_le]
  vis n := by
    unfold gTop
    aesop
  bot := rfl
  mono := monotone_id
  clause5 _ _ _ _ _ := rfl

/-- Pointwise maximum preserves witnesses with the same suppressor. Both guards
follow from the guard on the maximum; neither locality is discarded. -/
theorem Witness.max {g σ τ}
    (hσ : Witness g σ) (hτ : Witness g τ) : Witness g fun a => max (σ a) (τ a) where
  anti := hσ.anti
  vis := hσ.vis
  bot := by rw [hσ.bot, hτ.bot, max_self]
  mono := fun _ _ h => max_le_max (hσ.mono h) (hτ.mono h)
  clause5 := by
    intro a k hk i hi
    rw [hσ.clause5 a k (by grind) i hi,
      hτ.clause5 a k (by grind) i hi,
      extVisibilityReplace_max _ _ hi]

/-! ## The controller-capped witness -/

section Capped

/-- Replacing back: `(x ⊔⁺ₖ i) ⊔⁺ₖ (fp x) = x` when `x` moves and `i < k`. -/
theorem evr_evr_finitePart {α k i} (hfp : finitePart α < k) (hi : i < k) :
    extVisibilityReplace (extVisibilityReplace (ofOrd α) k i) k (finitePart α) = ofOrd α := by
  grind [extVisibilityReplace_of_finitePart_lt, finitePart_limitPart_add_nat, limitPart_limitPart_add_nat, limitPart_add_finitePart]

variable {D : Type*} (grade : D → ℕ) (E p : D → ExtOrd) (c : D)

/-- **The key step**: at a threshold `k ≤ K` with `cap ≤ g k`, if `σ x` exceeds the cap then
so does `σ` at every replacement of `x` — otherwise `σ`'s clause 5 at the replaced point would
pull `σ x` below the cap. -/
theorem cap_le_of_evr {g : ℕ → ExtOrd} {σ} (hσmono : Monotone σ)
    (hσevr : ∀ x k, σ x ≤ g k → ∀ i, i ≤ k →
      σ (extVisibilityReplace x k i) = extVisibilityReplace (σ x) k i)
    {cap k} (hvis : SelfVis k cap) (hcap : cap ≤ g k)
    {x} (hx : cap < σ x) {i} (hi : i ≤ k) :
    cap ≤ σ (extVisibilityReplace x k i) := by
  by_contra hlt
  have hlt := not_le.mp hlt
  rcases x.cases with rfl | rfl | ⟨α, rfl⟩
  · grind [extVisibilityReplace_bot]
  · grind [extVisibilityReplace_top]
  · by_cases hfp : finitePart α < k
    · rcases lt_or_eq_of_le hi with hik | hik
      · -- the replaced point is active for `σ`; replace back to `x`
        have h5 := hσevr _ k (hlt.le.trans hcap) _ hfp.le
        rw [evr_evr_finitePart hfp hik] at h5
        have : σ (ofOrd α) ≤ cap := by
          grind [extVisibilityReplace_le_of_le_selfVis]
        grind
      exact absurd hx (not_lt.mpr ((hσmono (by
        rw [hik, extVisibilityReplace_of_finitePart_lt hfp, ofOrd_le_ofOrd]
        conv_lhs => rw [← limitPart_add_finitePart α]
        exact add_le_add le_rfl (by exact_mod_cast hfp.le))).trans hlt.le))
    grind [extVisibilityReplace_of_le_finitePart]

/-- **The controller-capped witness.**  From an actual locality toward the controller `c` of
maximal grade `K` with a `K`-self-visible nonbottom cap `p c`: a transformation witness whose
shifter is bounded by the cap, **equals the displayed target at every source**, commutes with
every replacement at thresholds `≤ K` unconditionally, and propagates `⊥`. -/
theorem exists_cappedWitness (hmax : ∀ d, grade d ≤ grade c) (hvis : SelfVis (grade c) (p c))
    (hne : p c ≠ ⊥) (hloc : TransformsTo grade E (fun d => min (p d) (p c))) :
    ∃ (g' : ℕ → ExtOrd) (τ : ExtOrd → ExtOrd),
      (∀ n m, n < m → g' m ≤ g' n) ∧ (∀ n, SelfVis n (g' n)) ∧ τ ⊥ = ⊥ ∧ Monotone τ ∧
      (∀ x k, τ x ≤ g' k → ∀ i, i ≤ k →
        τ (extVisibilityReplace x k i) = extVisibilityReplace (τ x) k i) ∧
      (∀ d, min (p d) (p c) = min (τ (E d)) (g' (grade d))) ∧
      (∀ x, τ x ≤ p c) ∧ (∀ d, τ (E d) = min (p d) (p c)) ∧
      (∀ x k i, k ≤ grade c → i ≤ k →
        τ (extVisibilityReplace x k i) = extVisibilityReplace (τ x) k i) ∧
      (∀ x, τ x = ⊥ → ∀ k i, i ≤ k → τ (extVisibilityReplace x k i) = ⊥) := by
  obtain ⟨g, σ, hanti, hgvis, hbot, hmono, hevr, hrow⟩ := hloc
  have hcapg : p c ≤ g (grade c) := by
    grind
  have hgk : ∀ k, k ≤ grade c → p c ≤ g k := fun k hk =>
    hcapg.trans (by grind)
  -- clause 5 of the capped shifter against the capped suppressor
  have h5 : ∀ x k, min (σ x) (p c) ≤ (if k ≤ grade c then min (g k) (p c) else ⊥) → ∀ i, i ≤ k →
      min (σ (extVisibilityReplace x k i)) (p c) =
        extVisibilityReplace (min (σ x) (p c)) k i := by
    intro x k hact i hi
    split_ifs at hact with hk
    · have hcapk := selfVis_mono hvis hk
      rcases le_or_gt (σ x) (p c) with hle | hlt
      · grind [extVisibilityReplace_le_of_le_selfVis]
      · rw [min_eq_right hlt.le]
        rw [min_eq_right (cap_le_of_evr hmono hevr hcapk (by grind) hlt hi),
          evr_eq_self_of_selfVis hcapk]
    grind [bot_le, extVisibilityReplace_bot]
  refine ⟨fun k => if k ≤ grade c then min (g k) (p c) else ⊥, fun x => min (σ x) (p c),
    ?_, ?_, ?_, ?_, h5, ?_, by simp, ?_, ?_, ?_⟩
  · intro n m hnm
    dsimp only
    split_ifs with h1 h2 h2
    all_goals grind [min_le_min, bot_le]
  · intro n
    dsimp only
    split_ifs with h
    all_goals grind [selfVis_min, selfVis_mono, selfVis_bot]
  · change min (σ ⊥) (p c) = ⊥
    rw [hbot, min_eq_left bot_le]
  · exact fun _ _ h => min_le_min (hmono h) le_rfl
  · intro d
    have h := hrow d
    simp only at h
    grind
  · intro d
    grind [min_eq_right]
  · intro x k i hk hi
    apply h5 x k _ i hi
    rw [ite_eq_left hk]
    exact le_min ((min_le_right _ _).trans (hgk k hk)) (min_le_right _ _)
  · intro x hx k i hi
    change min (σ x) (p c) = ⊥ at hx
    have := h5 x k (by rw [hx]; exact bot_le) i hi
    rw [hx, extVisibilityReplace_bot] at this
    exact this

end Capped

/-- Controller capping retains a global bound as well as exact readback. The common
top/bottom suppressor makes this witness usable with pointwise maximum. -/
theorem exists_bounded_exact_capped_witness {D grade}
    {E p : D → ExtOrd} {c} (hmax : ∀ d, grade d ≤ grade c)
    (hvis : SelfVis (grade c) (p c))
    (hloc : TransformsTo grade E fun d => min (p d) (p c)) :
    ∃ τ : ExtOrd → ExtOrd, Witness (gTop (grade c)) τ ∧
      (∀ x, τ x ≤ p c) ∧ ∀ d, τ (E d) = min (p d) (p c) := by
  by_cases hb : p c = ⊥
  · exact ⟨fun _ => ⊥, ⟨(witness_id _).anti, (witness_id _).vis, rfl, monotone_const,
        by simp⟩, by simp, by grind⟩
  obtain ⟨_, τ, _, _, hbot, hmono, _, _, hbound, hsrc, hcomm, hprop⟩ :=
    exists_cappedWitness grade E p c hmax hvis hb hloc
  refine ⟨τ, ⟨(witness_id _).anti, (witness_id _).vis, hbot, hmono, ?_⟩,
    hbound, hsrc⟩
  grind [gTop_of_gt, extVisibilityReplace_bot]

end VaughtConjecture.Knight
