/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import Mathlib.Order.Interval.Finset.Fin
public import VaughtConjecture.Knight.SemScheme

@[expose] public section

namespace VaughtConjecture.Knight

open Value ExtOrd

/-! ### Label arithmetic: ω-blocks and codes -/

namespace Value

private theorem extVisReplace_eq_self_of_selfVis {v : ExtOrd} {k : ℕ}
    (h : extVisibilityReplace v k k = v) (i : ℕ) : extVisibilityReplace v k i = v := by
  rcases (extVisibilityReplace_self_iff v k).mp h with rfl | rfl | ⟨α, rfl, hfp⟩
  · rfl
  · rfl
  · rw [extVisibilityReplace_ofOrd, visibilityReplace, ite_eq_right (not_lt.mpr hfp)]

theorem finitePart_natCast (n : ℕ) : finitePart (n : Ordinal.{0}) = n := by
  have h := finitePart_spec (n : Ordinal.{0})
  rw [Ordinal.mod_eq_of_lt (Ordinal.natCast_lt_omega0 n)] at h
  exact_mod_cast h.symm

theorem limitPart_natCast (n : ℕ) : limitPart (n : Ordinal.{0}) = 0 := by
  rw [limitPart, Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 n), mul_zero]

theorem limitPart_omega0_mul (u : Ordinal.{0}) :
    limitPart (Ordinal.omega0 * u) = Ordinal.omega0 * u := by
  rw [limitPart, Ordinal.mul_div_cancel u Ordinal.omega0_ne_zero]

theorem limitPart_code (u : Ordinal.{0}) (m : ℕ) :
    limitPart (Ordinal.omega0 * u + m) = Ordinal.omega0 * u := by
  conv_lhs => rw [← limitPart_omega0_mul u]
  rw [limitPart_limitPart_add_nat, limitPart_omega0_mul]

theorem finitePart_code (u : Ordinal.{0}) (m : ℕ) :
    finitePart (Ordinal.omega0 * u + m) = m := by
  conv_lhs => rw [← limitPart_omega0_mul u]
  rw [finitePart_limitPart_add_nat]

private theorem eq_limitPart_of_fp0 {β : Ordinal.{0}} (h : finitePart β = 0) : limitPart β = β := by
  have := decomposition β; rwa [h, Nat.cast_zero, add_zero] at this

private theorem lt_limitPart_add_omega0 (x : Ordinal.{0}) : x < limitPart x + Ordinal.omega0 := by
  conv_lhs => rw [← decomposition x]
  exact add_lt_add_right (Ordinal.natCast_lt_omega0 _) _

theorem limitPart_add_omega0_le {x y : Ordinal.{0}} (h : limitPart x < limitPart y) :
    limitPart x + Ordinal.omega0 ≤ limitPart y := by
  rw [limitPart, ← Ordinal.mul_succ]
  exact (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.monotone
    (Order.succ_le_of_lt ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.lt_iff_lt.mp h))

theorem lt_of_limitPart_lt {x y : Ordinal.{0}} (h : limitPart x < limitPart y) : x < y :=
  ((lt_limitPart_add_omega0 x).trans_le (limitPart_add_omega0_le h)).trans_le (limitPart_le y)

theorem code_lt_code_of_lt {u v : Ordinal.{0}} (h : u < v) (m n : ℕ) :
    Ordinal.omega0 * u + m < Ordinal.omega0 * v + n :=
  lt_of_limitPart_lt (by rw [limitPart_code, limitPart_code]; exact (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono h)

private theorem code_le_code {u v : Ordinal.{0}} (h : u ≤ v) {m n : ℕ} (hmn : m ≤ n) :
    Ordinal.omega0 * u + m ≤ Ordinal.omega0 * v + n :=
  add_le_add ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.monotone h) (Nat.cast_le.mpr hmn)

theorem finitePart_limitPart (x : Ordinal.{0}) : finitePart (limitPart x) = 0 := by
  have h := finitePart_limitPart_add_nat x 0; rwa [Nat.cast_zero, add_zero] at h

theorem limitPart_idem (x : Ordinal.{0}) : limitPart (limitPart x) = limitPart x :=
  eq_limitPart_of_fp0 (finitePart_limitPart x)

theorem code_add_lt_mul {u v : Ordinal.{0}} (h : u < v) (m : ℕ) :
    Ordinal.omega0 * u + m < Ordinal.omega0 * v :=
  ((add_lt_add_right (Ordinal.natCast_lt_omega0 m) _).trans_eq (Ordinal.mul_succ _ _).symm).trans_le
    ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.monotone (Order.succ_le_of_lt h))

theorem finitePart_le_of_le {x y : Ordinal.{0}} (hlim : limitPart x = limitPart y) (hxy : x ≤ y) :
    finitePart x ≤ finitePart y := by
  have h1 : limitPart y + (finitePart x : Ordinal) ≤ limitPart y + (finitePart y : Ordinal) := by
    rw [← hlim, decomposition, hlim, decomposition]; exact hxy
  exact_mod_cast (add_le_add_iff_left (limitPart y)).mp h1

private theorem limitPart_eq_of_mem_block {x q : Ordinal.{0}} (h1 : limitPart x ≤ q)
    (h2 : q < limitPart x + Ordinal.omega0) : limitPart q = limitPart x :=
  le_antisymm (not_lt.mp fun hlt => not_le.mpr h2 ((limitPart_add_omega0_le hlt).trans (limitPart_le q)))
    ((limitPart_idem x).symm.trans_le (limitPart_mono h1))

end Value

namespace Transform

/-! ### The step suppressor and step shifters -/

def stepSuppressor (K : ℕ) : ℕ → ExtOrd := fun k => if k ≤ K then ⊤ else ⊥

structure IsStepShifter (K : ℕ) (σ : ExtOrd → ExtOrd) : Prop where
  map_bot : σ ⊥ = ⊥
  mono : Monotone σ
  selfVis : ∀ (x : ExtOrd) (k : ℕ), k ≤ K → extVisibilityReplace x k k = x →
    extVisibilityReplace (σ x) k k = σ x
  blockwise : ∀ ξ : Ordinal.{0},
    (∃ β : Ordinal.{0}, finitePart β = 0 ∧
      ∀ i : ℕ, i ≤ K → σ (ofOrd (limitPart ξ + i)) = ofOrd (β + i)) ∨
    (∃ c : ExtOrd, extVisibilityReplace c K K = c ∧
      ∀ i : ℕ, i ≤ K → σ (ofOrd (limitPart ξ + i)) = c)
  bot_blocks : ∀ ξ ζ : Ordinal.{0}, limitPart ξ = limitPart ζ →
    σ (ofOrd ξ) = ⊥ → σ (ofOrd ζ) = ⊥

theorem IsStepShifter.clause5 {K : ℕ} {σ : ExtOrd → ExtOrd} (h : IsStepShifter K σ) :
    ∀ (α : ExtOrd) (k : ℕ), σ α ≤ stepSuppressor K k → ∀ i : ℕ, i ≤ k →
      σ (extVisibilityReplace α k i) = extVisibilityReplace (σ α) k i := by
  intro α k hguard i hi
  by_cases hk : k ≤ K
  · rcases ExtOrd.cases α with rfl | rfl | ⟨ξ, rfl⟩
    · rw [extVisibilityReplace_bot, h.map_bot, extVisibilityReplace_bot]
    · rw [extVisibilityReplace_top,
        extVisReplace_eq_self_of_selfVis (h.selfVis ⊤ k hk (extVisibilityReplace_top k k)) i]
    · by_cases hfp : k ≤ finitePart ξ
      · have hself : extVisibilityReplace (ofOrd ξ) k k = ofOrd ξ :=
          (extVisibilityReplace_self_iff _ k).mpr (Or.inr (Or.inr ⟨ξ, rfl, hfp⟩))
        rw [extVisReplace_eq_self_of_selfVis hself i, extVisReplace_eq_self_of_selfVis (h.selfVis _ k hk hself) i]
      · rw [not_le] at hfp
        have hrepl : extVisibilityReplace (ofOrd ξ) k i = ofOrd (limitPart ξ + i) := by
          rw [extVisibilityReplace_ofOrd, visibilityReplace, ite_eq_left hfp]; rfl
        have hξ : ofOrd ξ = ofOrd (limitPart ξ + (finitePart ξ : ℕ)) := by rw [decomposition]
        rcases h.blockwise ξ with ⟨β, hβ0, haff⟩ | ⟨c, hcvis, hconst⟩
        · have hβ : limitPart β = β := eq_limitPart_of_fp0 hβ0
          rw [hrepl, haff i (hi.trans hk), hξ, haff (finitePart ξ) (hfp.le.trans hk),
            extVisibilityReplace_ofOrd, visibilityReplace,
            ite_eq_left (by rw [← hβ, finitePart_limitPart_add_nat]; exact hfp),
            ordinalReplace, ← hβ, limitPart_limitPart_add_nat, hβ]
        · rw [hrepl, hconst i (hi.trans hk), hξ, hconst (finitePart ξ) (hfp.le.trans hk),
            extVisReplace_eq_self_of_selfVis (extVisReplace_self_of_le hcvis hk) i]
  · rw [stepSuppressor, ite_eq_right hk] at hguard
    have hbot : σ α = ⊥ := le_bot_iff.mp hguard
    rw [hbot, extVisibilityReplace_bot]
    rcases ExtOrd.cases α with rfl | rfl | ⟨ξ, rfl⟩
    · rw [extVisibilityReplace_bot, h.map_bot]
    · rw [extVisibilityReplace_top, hbot]
    · rw [extVisibilityReplace_ofOrd, visibilityReplace]
      split_ifs
      · exact h.bot_blocks ξ _ (limitPart_limitPart_add_nat ξ i).symm hbot
      · exact hbot

theorem IsStepShifter.transformsTo {D : Type*} {grade : D → ℕ} {K : ℕ} {σ : ExtOrd → ExtOrd}
    (h : IsStepShifter K σ) (hK : ∀ d, grade d ≤ K) (p : D → ExtOrd) :
    TransformsTo grade p (fun d => σ (p d)) :=
  ⟨stepSuppressor K, σ,
    fun n m hnm => by unfold stepSuppressor; split_ifs <;> first | exact le_rfl | exact bot_le | omega,
    fun n => by unfold stepSuppressor; split_ifs <;> rfl,
    h.map_bot, h.mono, h.clause5,
    fun d => by rw [stepSuppressor, ite_eq_left (hK d), min_top_right]⟩

/-! ### The Cap Lemma -/

theorem TransformsTo.cap {D : Type*} {grade : D → ℕ} {p q : D → ExtOrd} {K : ℕ} {γ : ExtOrd}
    (h : TransformsTo grade p q) (hK : ∀ d, grade d ≤ K)
    (hγ : extVisibilityReplace γ K K = γ) :
    TransformsTo grade p (fun d => min (q d) γ) := by
  obtain ⟨g, σ, hg_dec, hg_vis, hσ_bot, hσ_mono, hσ_vis, hσ_eq⟩ := h
  refine ⟨fun k => if k ≤ K then min (g k) γ else ⊥, σ,
    fun n m hnm => by dsimp only; split_ifs <;> first | exact min_le_min (hg_dec n m hnm) le_rfl | exact bot_le | exact le_rfl | omega,
    fun n => by
      dsimp only; split_ifs with hn
      · rcases min_cases (g n) γ with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
        · exact hg_vis n
        · exact (extVisReplace_self_of_le hγ hn).symm
      · rfl,
    hσ_bot, hσ_mono,
    fun α k hle i hi => by
      dsimp only at hle; split_ifs at hle
      · exact hσ_vis α k (hle.trans (min_le_left _ _)) i hi
      · exact hσ_vis α k ((le_bot_iff.mp hle).le.trans bot_le) i hi,
    fun d => by dsimp only; rw [ite_eq_left (hK d), ← min_assoc, ← hσ_eq d]⟩

end Transform

open Transform

theorem RespectsSemanticsBelow.cap {ι : Type*} [DecidableEq ι] {A : Finset ι}
    {D : CellScheme A} {sem : Semantics D} {BJ : Finset ι × ℕ} {r : D.below BJ → ExtOrd}
    (h : RespectsSemanticsBelow sem BJ r) {γ : ExtOrd}
    (hγ : extVisibilityReplace γ BJ.2 BJ.2 = γ) :
    RespectsSemanticsBelow sem BJ (fun d => min (r d) γ) where
  orderly d := by
    dsimp only; rcases min_cases (r d) γ with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · exact h.orderly d
    · exact (extVisReplace_self_of_le hγ d.2.2).symm
  locality Sig := by
    have key := (h.locality Sig).cap (fun d => (d.2.trans Sig.2).2) hγ
    convert key using 1; funext d; conv_lhs => rw [min_min_min_comm, min_self]
  availability Sig Xi₀ hscope hgrade := by
    obtain ⟨Xi, hcell, hle⟩ := h.availability Sig Xi₀ hscope hgrade
    exact ⟨Xi, hcell, min_le_min hle le_rfl⟩

namespace Transform

/-! ### The canonical alphabet: items and ranks -/

noncomputable def items (S : Finset Ordinal.{0}) (K : ℕ) : Finset Ordinal.{0} :=
  (S.filter fun s => finitePart s ≤ K).image limitPart ∪ S.filter fun s => K + 1 ≤ finitePart s

variable {S : Finset Ordinal.{0}} {K : ℕ}

theorem limitPart_mem_items {s : Ordinal.{0}} (hs : s ∈ S) (hfp : finitePart s ≤ K) :
    limitPart s ∈ items S K :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hs, hfp⟩))

private theorem items_fp {p : Ordinal.{0}} (hp : p ∈ items S K) :
    finitePart p = 0 ∨ K + 1 ≤ finitePart p := by
  rcases Finset.mem_union.mp hp with h | h
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp h; exact Or.inl (finitePart_limitPart s)
  · exact Or.inr (Finset.mem_filter.mp h).2

theorem items_card_le : (items S K).card ≤ S.card :=
  (Finset.card_union_le _ _).trans <| (Nat.add_le_add_right Finset.card_image_le _).trans_eq <| by
    rw [Finset.filter_congr (p := fun s => K + 1 ≤ finitePart s) (q := fun s => ¬ finitePart s ≤ K) (fun _ _ => by omega)]
    exact Finset.card_filter_add_card_filter_not _

noncomputable def rank (S : Finset Ordinal.{0}) (K : ℕ) (x : Ordinal.{0}) : ℕ :=
  ((items S K).filter fun p => p ≤ x).card

theorem rank_mono {x y : Ordinal.{0}} (hxy : x ≤ y) : rank S K x ≤ rank S K y :=
  Finset.card_le_card fun _ hq => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.trans hxy⟩

theorem rank_le_card (x : Ordinal.{0}) : rank S K x ≤ (items S K).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private theorem rank_eq_zero_iff {x : Ordinal.{0}} :
    rank S K x = 0 ↔ ∀ p ∈ items S K, ¬ p ≤ x := by
  rw [rank, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem rank_pos_of_item {p x : Ordinal.{0}} (hp : p ∈ items S K) (hpx : p ≤ x) :
    1 ≤ rank S K x :=
  Nat.one_le_iff_ne_zero.mpr fun h => rank_eq_zero_iff.mp h p hp hpx

private theorem rank_eq_of_forall {x y : Ordinal.{0}} (hxy : x ≤ y)
    (h : ∀ p ∈ items S K, p ≤ y → p ≤ x) : rank S K x = rank S K y :=
  le_antisymm (rank_mono hxy) (Finset.card_le_card fun q hq => by
    rw [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, h q hq.1 hq.2⟩)

private theorem rank_lt_rank_of_item {x y p : Ordinal.{0}} (hxy : x ≤ y) (hp : p ∈ items S K)
    (hpx : x < p) (hpy : p ≤ y) : rank S K x < rank S K y :=
  Finset.card_lt_card ⟨fun _ hq => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.trans hxy⟩,
    fun hsub => not_le.mpr hpx (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hp, hpy⟩))).2⟩

private theorem item_le_block_of_le {x p : Ordinal.{0}} {i : ℕ} (hp : p ∈ items S K) (hi : i ≤ K)
    (hpy : p ≤ limitPart x + i) : p ≤ limitPart x := by
  by_contra hpx; rw [not_le] at hpx
  have hblock := limitPart_eq_of_mem_block hpx.le (hpy.trans_lt (add_lt_add_right (Ordinal.natCast_lt_omega0 i) _))
  rcases items_fp hp with h0 | hhigh
  · exact ne_of_gt hpx ((eq_limitPart_of_fp0 h0).symm.trans hblock)
  · have hlt : limitPart x + (i : Ordinal) < p := by
      conv_rhs => rw [← decomposition p, hblock]
      exact add_lt_add_right (Nat.cast_lt.mpr (by omega)) _
    exact not_le.mpr hlt hpy

/-! ### The canonical normalizer -/

theorem code_selfVis {u : Ordinal.{0}} {m k : ℕ} (h : k ≤ m) :
    extVisibilityReplace (ofOrd (Ordinal.omega0 * u + m)) k k = ofOrd (Ordinal.omega0 * u + m) :=
  (extVisibilityReplace_self_iff _ _).mpr (Or.inr (Or.inr ⟨_, rfl, by rw [finitePart_code]; exact h⟩))

noncomputable def canonicalNormalizer (S : Finset Ordinal.{0}) (K : ℕ) : ExtOrd → ExtOrd
  | ⊥ => ⊥
  | some ⊤ => ofOrd (Ordinal.omega0 * (items S K).card + ((K + 1 : ℕ) : Ordinal))
  | some (some x) =>
    if (∃ p ∈ items S K, limitPart p = limitPart x) ∧
        ∀ p ∈ items S K, limitPart p = limitPart x → x < p then
      ofOrd (Ordinal.omega0 * rank S K x + K)
    else if limitPart x ∈ items S K ∧ finitePart x ≤ K then
      ofOrd (Ordinal.omega0 * (rank S K x - 1 : ℕ) + finitePart x)
    else if rank S K x = 0 then ⊥
    else ofOrd (Ordinal.omega0 * (rank S K x - 1 : ℕ) + ((K + 1 : ℕ) : Ordinal))

@[simp] theorem canonicalNormalizer_top :
    canonicalNormalizer S K ⊤ = ofOrd (Ordinal.omega0 * (items S K).card + ((K + 1 : ℕ) : Ordinal)) := rfl

private theorem norm_ofOrd (x : Ordinal.{0}) :
    canonicalNormalizer S K (ofOrd x) =
      if (∃ p ∈ items S K, limitPart p = limitPart x) ∧
          ∀ p ∈ items S K, limitPart p = limitPart x → x < p then
        ofOrd (Ordinal.omega0 * rank S K x + K)
      else if limitPart x ∈ items S K ∧ finitePart x ≤ K then
        ofOrd (Ordinal.omega0 * (rank S K x - 1 : ℕ) + finitePart x)
      else if rank S K x = 0 then ⊥
      else ofOrd (Ordinal.omega0 * (rank S K x - 1 : ℕ) + ((K + 1 : ℕ) : Ordinal)) := rfl

private theorem norm_affine {x : Ordinal.{0}} (hmem : limitPart x ∈ items S K) (hfp : finitePart x ≤ K) :
    canonicalNormalizer S K (ofOrd x) = ofOrd (Ordinal.omega0 * (rank S K x - 1 : ℕ) + finitePart x) := by
  rw [norm_ofOrd, ite_eq_right (fun hc => not_lt.mpr (limitPart_le x) (hc.2 _ hmem (limitPart_idem x))),
    ite_eq_left ⟨hmem, hfp⟩]

theorem canonicalNormalizer_eq_bot_iff {x : Ordinal.{0}} :
    canonicalNormalizer S K (ofOrd x) = ⊥ ↔
      rank S K x = 0 ∧ ¬ ∃ p ∈ items S K, limitPart p = limitPart x := by
  rw [norm_ofOrd]
  split_ifs with h1 h2 h3
  · exact ⟨fun h => (ofOrd_ne_bot _ h).elim, fun h => (h.2 h1.1).elim⟩
  · exact ⟨fun h => (ofOrd_ne_bot _ h).elim, fun h => (h.2 ⟨_, h2.1, limitPart_idem x⟩).elim⟩
  · refine ⟨fun _ => ⟨h3, fun hex => h1 ⟨hex, fun p hp _ => not_le.mp fun hle => ?_⟩⟩, fun _ => rfl⟩
    have := rank_pos_of_item hp hle; omega
  · exact ⟨fun h => (ofOrd_ne_bot _ h).elim, fun h => (h3 h.1).elim⟩

private theorem code_le_of_lex {u₁ u₂ m₁ m₂ : ℕ} (h : u₁ < u₂ ∨ u₁ = u₂ ∧ m₁ ≤ m₂) :
    ofOrd (Ordinal.omega0 * (u₁ : ℕ) + (m₁ : ℕ)) ≤ ofOrd (Ordinal.omega0 * (u₂ : ℕ) + (m₂ : ℕ)) :=
  ofOrd_le_ofOrd.mpr <| by
    rcases h with hlt | ⟨rfl, hm⟩
    · exact (code_lt_code_of_lt (Nat.cast_lt.mpr hlt) m₁ m₂).le
    · exact code_le_code le_rfl hm

private theorem canonicalNormalizer_mono : Monotone (canonicalNormalizer S K) := by
  intro a b hab
  rcases ExtOrd.cases a with rfl | rfl | ⟨x, rfl⟩
  · exact bot_le
  · rw [top_le_iff.mp hab]
  · rcases ExtOrd.cases b with rfl | rfl | ⟨y, rfl⟩
    · exact (not_ofOrd_le_bot x hab).elim
    · rw [canonicalNormalizer_top, norm_ofOrd]
      split_ifs with h1 h2 h3
      · exact code_le_of_lex (by have := rank_le_card (S := S) (K := K) x; omega)
      · exact code_le_of_lex (by have := rank_le_card (S := S) (K := K) x; have := h2.2; omega)
      · exact bot_le
      · exact code_le_of_lex (by have := rank_le_card (S := S) (K := K) x; omega)
    · have hxy : x ≤ y := ofOrd_le_ofOrd.mp hab
      have hrxy : rank S K x ≤ rank S K y := rank_mono hxy
      have h3b_lt (hx1 : (∃ p ∈ items S K, limitPart p = limitPart x) ∧
            ∀ p ∈ items S K, limitPart p = limitPart x → x < p)
          (hy1 : ¬ ((∃ p ∈ items S K, limitPart p = limitPart y) ∧
            ∀ p ∈ items S K, limitPart p = limitPart y → y < p)) : rank S K x < rank S K y := by
        obtain ⟨p₀, hp₀, hp₀l⟩ := hx1.1
        by_cases hsame : limitPart y = limitPart x
        · have hall : ¬ ∀ p ∈ items S K, limitPart p = limitPart y → y < p :=
            fun h => hy1 ⟨⟨p₀, hp₀, hp₀l.trans hsame.symm⟩, h⟩
          simp only [not_forall, not_lt] at hall
          obtain ⟨p₁, hp₁, hl₁, hp₁y⟩ := hall
          exact rank_lt_rank_of_item hxy hp₁ (hx1.2 p₁ hp₁ (hl₁.trans hsame)) hp₁y
        · have hlxy : limitPart x < limitPart y := lt_of_le_of_ne (limitPart_mono hxy) (Ne.symm hsame)
          exact rank_lt_rank_of_item hxy hp₀ (hx1.2 p₀ hp₀ hp₀l)
            (((hp₀l ▸ lt_limitPart_add_omega0 p₀).trans_le (limitPart_add_omega0_le hlxy)).le.trans (limitPart_le y))
      have haff_pos {z : Ordinal.{0}} (hz : limitPart z ∈ items S K ∧ finitePart z ≤ K) : 1 ≤ rank S K z :=
        rank_pos_of_item hz.1 (limitPart_le z)
      have haff_y (hy2 : limitPart y ∈ items S K ∧ finitePart y ≤ K) (hneq : limitPart y ≠ limitPart x) :
          rank S K x < rank S K y :=
        rank_lt_rank_of_item hxy hy2.1
          ((lt_limitPart_add_omega0 x).trans_le (limitPart_add_omega0_le (lt_of_le_of_ne (limitPart_mono hxy) hneq.symm)))
          (limitPart_le y)
      rw [norm_ofOrd x, norm_ofOrd y]
      by_cases hx1 : (∃ p ∈ items S K, limitPart p = limitPart x) ∧ ∀ p ∈ items S K, limitPart p = limitPart x → x < p
      · rw [ite_eq_left hx1]; split_ifs with hy1 hy2 hy3
        · exact code_le_of_lex (by omega)
        · obtain ⟨p₀, hp₀, hp₀l⟩ := hx1.1
          by_cases hsame : limitPart y = limitPart x
          · exact (not_lt.mpr (limitPart_le x) (hsame ▸ hx1.2 _ hy2.1 (by rw [limitPart_idem, hsame]))).elim
          · have hlxy : limitPart x < limitPart y := lt_of_le_of_ne (limitPart_mono hxy) (Ne.symm hsame)
            have h1 := rank_lt_rank_of_item (hx1.2 p₀ hp₀ hp₀l).le hp₀ (hx1.2 p₀ hp₀ hp₀l) le_rfl
            have hp₀lt : p₀ < limitPart y := (hp₀l ▸ lt_limitPart_add_omega0 p₀).trans_le (limitPart_add_omega0_le hlxy)
            have h2 := rank_lt_rank_of_item (hp₀lt.le.trans (limitPart_le y)) hy2.1 hp₀lt (limitPart_le y)
            exact code_le_of_lex (by omega)
        · have := h3b_lt hx1 hy1; omega
        · have := h3b_lt hx1 hy1; exact code_le_of_lex (by omega)
      · rw [ite_eq_right hx1]
        by_cases hx2 : limitPart x ∈ items S K ∧ finitePart x ≤ K
        · rw [ite_eq_left hx2]; split_ifs with hy1 hy2 hy3
          · have := haff_pos hx2; exact code_le_of_lex (by omega)
          · by_cases hsame : limitPart y = limitPart x
            · have := finitePart_le_of_le hsame.symm hxy; exact code_le_of_lex (by omega)
            · have := haff_y hy2 hsame; have := haff_pos hx2; exact code_le_of_lex (by omega)
          · have := haff_pos hx2; omega
          · have := hx2.2; exact code_le_of_lex (by omega)
        · rw [ite_eq_right hx2]
          by_cases hx3 : rank S K x = 0
          · rw [ite_eq_left hx3]; exact bot_le
          · rw [ite_eq_right hx3]; split_ifs with hy1 hy2 hy3
            · exact code_le_of_lex (by omega)
            · by_cases hsame : limitPart y = limitPart x
              · exact (hx2 ⟨hsame ▸ hy2.1, (finitePart_le_of_le hsame.symm hxy).trans hy2.2⟩).elim
              · have := haff_y hy2 hsame; exact code_le_of_lex (by omega)
            · omega
            · exact code_le_of_lex (by omega)

/-! ### The canonical decoder: item enumeration -/

noncomputable def ordToNat (o : Ordinal.{0}) : ℕ := Cardinal.toNat o.card

private theorem ordToNat_natCast (n : ℕ) : ordToNat (n : Ordinal.{0}) = n := by
  rw [ordToNat, Ordinal.card_nat, Cardinal.toNat_natCast]

noncomputable def idx (S : Finset Ordinal.{0}) (K : ℕ) (p : Ordinal.{0}) : ℕ :=
  ((items S K).filter fun q => q < p).card

private theorem idx_lt_card {p : Ordinal.{0}} (hp : p ∈ items S K) : idx S K p < (items S K).card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => lt_irrefl p (Finset.mem_filter.mp (hsub hp)).2⟩

private theorem idx_lt_idx {p q : Ordinal.{0}} (hp : p ∈ items S K) (hpq : p < q) : idx S K p < idx S K q :=
  Finset.card_lt_card ⟨fun _ hr => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.trans hpq⟩,
    fun hsub => lt_irrefl p (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hp, hpq⟩))).2⟩

private theorem rank_item {p : Ordinal.{0}} (hp : p ∈ items S K) : rank S K p = idx S K p + 1 := by
  rw [rank, idx, show ((items S K).filter fun q => q ≤ p) = insert p ((items S K).filter fun q => q < p) by
    ext q; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hq, hqp⟩ => (lt_or_eq_of_le hqp).elim (fun h => Or.inr ⟨hq, h⟩) Or.inl,
      fun h => h.elim (fun h => h.symm ▸ ⟨hp, le_rfl⟩) fun ⟨hq, hqp⟩ => ⟨hq, hqp.le⟩⟩]
  exact Finset.card_insert_of_notMem fun hmem => lt_irrefl p (Finset.mem_filter.mp hmem).2

noncomputable def itemOfIdx (S : Finset Ordinal.{0}) (K : ℕ) (u : ℕ) : Ordinal.{0} :=
  if h : u < (items S K).card then (items S K).orderEmbOfFin rfl ⟨u, h⟩ else 0

private theorem itemOfIdx_mem {u : ℕ} (h : u < (items S K).card) : itemOfIdx S K u ∈ items S K := by
  rw [itemOfIdx, dite_eq_left h]; exact Finset.orderEmbOfFin_mem _ _ _

private theorem itemOfIdx_idx {p : Ordinal.{0}} (hp : p ∈ items S K) : itemOfIdx S K (idx S K p) = p := by
  have hlt := idx_lt_card hp
  have hidx : idx S K (itemOfIdx S K (idx S K p)) = idx S K p := by
    rw [itemOfIdx, dite_eq_left hlt]
    set e := (items S K).orderEmbOfFin rfl with he
    have himg : ((items S K).filter fun q => q < e ⟨idx S K p, hlt⟩) =
        (Finset.Iio (⟨idx S K p, hlt⟩ : Fin (items S K).card)).image e := by
      ext q; constructor
      · intro hq'; obtain ⟨hq, hql⟩ := Finset.mem_filter.mp hq'
        obtain ⟨j, rfl⟩ : q ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hq
        exact Finset.mem_image.mpr ⟨j, Finset.mem_Iio.mpr (e.strictMono.lt_iff_lt.mp hql), rfl⟩
      · intro hq'; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq'
        exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ _ _, e.strictMono (Finset.mem_Iio.mp hj)⟩
    rw [idx, himg, Finset.card_image_of_injective _ e.injective, Fin.card_Iio]
  rcases lt_trichotomy (itemOfIdx S K (idx S K p)) p with h | h | h
  · exact (Nat.ne_of_lt (idx_lt_idx (itemOfIdx_mem hlt) h) hidx).elim
  · exact h
  · exact (Nat.ne_of_lt (idx_lt_idx hp h) hidx.symm).elim

/-! ### The canonical decoder -/

noncomputable def decoderLow (S : Finset Ordinal.{0}) (K : ℕ) (p : Ordinal.{0}) : Ordinal.{0} :=
  max (limitPart p + K) (((items S K).filter fun q => q < p).sup id)

private theorem decoderLow_lt {p : Ordinal.{0}} (hp : K + 1 ≤ finitePart p) : decoderLow S K p < p := by
  have hp0 : (0 : Ordinal.{0}) < p := lt_of_le_of_ne (Ordinal.bot_eq_zero ▸ bot_le) fun h => by
    have h0 : finitePart (0 : Ordinal.{0}) = 0 := by simpa only [Nat.cast_zero] using finitePart_natCast 0
    rw [← h, h0] at hp; omega
  rw [decoderLow, max_lt_iff]
  exact ⟨by conv_rhs => rw [← decomposition p]
            exact add_lt_add_right (Nat.cast_lt.mpr (Nat.lt_of_succ_le hp) : (K : Ordinal) < finitePart p) _,
    (Finset.sup_lt_iff (Ordinal.bot_eq_zero.symm ▸ hp0)).mpr fun q hq => (Finset.mem_filter.mp hq).2⟩

private theorem le_finitePart_decoderLow (p : Ordinal.{0}) : K ≤ finitePart (decoderLow S K p) := by
  rw [decoderLow]
  rcases max_cases (limitPart p + (K : Ordinal)) (((items S K).filter fun q => q < p).sup id) with ⟨hm, -⟩ | ⟨hm, hlt⟩
  · rw [hm, finitePart_limitPart_add_nat]
  · rw [hm]
    have hne : ((items S K).filter fun q => q < p).Nonempty := by
      rcases Finset.eq_empty_or_nonempty ((items S K).filter fun q => q < p) with he | hne
      · rw [he, Finset.sup_empty, Ordinal.bot_eq_zero] at hlt
        exact (not_lt.mpr (Ordinal.bot_eq_zero ▸ bot_le) hlt).elim
      · exact hne
    obtain ⟨q, hqmem, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [Finset.mem_filter] at hqmem; rw [hsup, id_eq] at hlt ⊢
    have hqlim := limitPart_eq_of_mem_block (le_self_add.trans hlt.le) (hqmem.2.trans (lt_limitPart_add_omega0 p))
    rcases items_fp hqmem.1 with h0 | hhigh
    · exact (not_lt.mpr (((eq_limitPart_of_fp0 h0).symm.trans hqlim).symm ▸ le_self_add) hlt).elim
    · omega

noncomputable def blockItem (S : Finset Ordinal.{0}) (K : ℕ) (y : Ordinal.{0}) : Ordinal.{0} :=
  itemOfIdx S K (ordToNat (y / Ordinal.omega0))

noncomputable def canonicalDecoder (S : Finset Ordinal.{0}) (K : ℕ) : ExtOrd → ExtOrd
  | ⊥ => ⊥
  | some ⊤ => ⊤
  | some (some y) =>
    if y < Ordinal.omega0 * (items S K).card then
      if finitePart (blockItem S K y) = 0 then
        ofOrd (blockItem S K y + min (finitePart y) K)
      else if finitePart y ≤ K then ofOrd (decoderLow S K (blockItem S K y))
      else ofOrd (blockItem S K y)
    else ⊤

@[simp] theorem canonicalDecoder_bot : canonicalDecoder S K ⊥ = ⊥ := rfl

theorem canonicalDecoder_topRegion {y : Ordinal.{0}} (hy : ¬ y < Ordinal.omega0 * (items S K).card) :
    canonicalDecoder S K (ofOrd y) = ⊤ := ite_eq_right hy

theorem canonicalDecoder_interval {y : Ordinal.{0}} (hy : y < Ordinal.omega0 * (items S K).card)
    (h0 : finitePart (blockItem S K y) = 0) :
    canonicalDecoder S K (ofOrd y) = ofOrd (blockItem S K y + min (finitePart y) K) := by
  change (if _ then _ else _) = _; rw [ite_eq_left hy, ite_eq_left h0]

theorem canonicalDecoder_singLow {y : Ordinal.{0}} (hy : y < Ordinal.omega0 * (items S K).card)
    (h0 : ¬ finitePart (blockItem S K y) = 0) (hfp : finitePart y ≤ K) :
    canonicalDecoder S K (ofOrd y) = ofOrd (decoderLow S K (blockItem S K y)) := by
  change (if _ then _ else _) = _; rw [ite_eq_left hy, ite_eq_right h0, ite_eq_left hfp]

theorem canonicalDecoder_singHigh {y : Ordinal.{0}} (hy : y < Ordinal.omega0 * (items S K).card)
    (h0 : ¬ finitePart (blockItem S K y) = 0) (hfp : ¬ finitePart y ≤ K) :
    canonicalDecoder S K (ofOrd y) = ofOrd (blockItem S K y) := by
  change (if _ then _ else _) = _; rw [ite_eq_left hy, ite_eq_right h0, ite_eq_right hfp]

private theorem blockItem_code (u m : ℕ) : blockItem S K (Ordinal.omega0 * u + m) = itemOfIdx S K u := by
  rw [blockItem, Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
    Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 m), add_zero, ordToNat_natCast]

private theorem blockIdx_lt {y : Ordinal.{0}} (hy : y < Ordinal.omega0 * (items S K).card) :
    ordToNat (y / Ordinal.omega0) < (items S K).card ∧
      limitPart y = Ordinal.omega0 * (ordToNat (y / Ordinal.omega0) : ℕ) := by
  have hdiv : y / Ordinal.omega0 < ((items S K).card : Ordinal) :=
    (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hy
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (hdiv.trans (Ordinal.natCast_lt_omega0 _))
  have hcast : ((ordToNat (y / Ordinal.omega0) : ℕ) : Ordinal) = y / Ordinal.omega0 := by
    rw [hn, ordToNat_natCast]
  exact ⟨by rw [← hcast] at hdiv; exact_mod_cast hdiv, by rw [hcast]; rfl⟩

/-! ### The canonical normalizer is a step shifter -/

theorem isStepShifter_canonicalNormalizer : IsStepShifter K (canonicalNormalizer S K) where
  map_bot := rfl
  mono := canonicalNormalizer_mono
  selfVis := by
    intro x k hk hx
    rcases ExtOrd.cases x with rfl | rfl | ⟨ξ, rfl⟩
    · rfl
    · exact code_selfVis (hk.trans (Nat.le_succ K))
    · have hfp : k ≤ finitePart ξ := by
        rcases (extVisibilityReplace_self_iff _ _).mp hx with h | h | ⟨α, hα, hfp⟩
        · exact (ofOrd_ne_bot ξ h).elim
        · exact (ofOrd_ne_top ξ h).elim
        · rwa [ofOrd_inj.mp hα]
      rw [norm_ofOrd]
      split_ifs
      · exact code_selfVis hk
      · exact code_selfVis hfp
      · rfl
      · exact code_selfVis (hk.trans (Nat.le_succ K))
  blockwise ξ := by
    have hrk (i : ℕ) (hi : i ≤ K) : rank S K (limitPart ξ) = rank S K (limitPart ξ + (i : ℕ)) :=
      rank_eq_of_forall le_self_add fun q hq hqy => item_le_block_of_le hq hi hqy
    by_cases hmem : limitPart ξ ∈ items S K
    · left
      refine ⟨Ordinal.omega0 * (rank S K (limitPart ξ) - 1 : ℕ),
        (limitPart_omega0_mul _ ▸ finitePart_limitPart _), fun i hi => ?_⟩
      rw [norm_affine (by rwa [limitPart_limitPart_add_nat]) (by rwa [finitePart_limitPart_add_nat]),
        ← hrk i hi, finitePart_limitPart_add_nat]
    · by_cases hblock : ∃ p ∈ items S K, limitPart p = limitPart ξ
      · right
        refine ⟨ofOrd (Ordinal.omega0 * rank S K (limitPart ξ) + K), code_selfVis le_rfl, fun i hi => ?_⟩
        rw [norm_ofOrd, ite_eq_left, ← hrk i hi]
        refine ⟨by simpa only [limitPart_limitPart_add_nat] using hblock, fun q hq hql => ?_⟩
        rw [limitPart_limitPart_add_nat] at hql
        rcases items_fp hq with h0 | hhigh
        · exact (hmem (by rw [← hql, eq_limitPart_of_fp0 h0]; exact hq)).elim
        · conv_rhs => rw [← decomposition q, hql]
          exact add_lt_add_right (Nat.cast_lt.mpr (by omega)) _
      · by_cases h0 : rank S K (limitPart ξ) = 0
        · right
          refine ⟨⊥, extVisibilityReplace_bot K K, fun i hi => canonicalNormalizer_eq_bot_iff.mpr
            ⟨(hrk i hi).symm.trans h0, fun ⟨q, hq, hql⟩ => hblock ⟨q, hq, hql.trans (limitPart_limitPart_add_nat ξ i)⟩⟩⟩
        · right
          refine ⟨ofOrd (Ordinal.omega0 * (rank S K (limitPart ξ) - 1 : ℕ) + ((K + 1 : ℕ) : Ordinal)),
            code_selfVis (Nat.le_succ K), fun i hi => ?_⟩
          rw [norm_ofOrd,
            ite_eq_right (fun ⟨⟨q, hq, hql⟩, _⟩ => hblock ⟨q, hq, hql.trans (limitPart_limitPart_add_nat ξ i)⟩),
            ite_eq_right (fun ⟨hm, _⟩ => hmem (limitPart_limitPart_add_nat ξ i ▸ hm)),
            ite_eq_right (fun h => h0 ((hrk i hi).trans h)), ← hrk i hi]
  bot_blocks ξ ζ hlim hbot := by
    rw [canonicalNormalizer_eq_bot_iff] at hbot ⊢
    refine ⟨rank_eq_zero_iff.mpr fun p hp hpz => ?_, fun ⟨p, hp, hpl⟩ => hbot.2 ⟨p, hp, hpl.trans hlim.symm⟩⟩
    by_cases hpl : limitPart p = limitPart ζ
    · exact hbot.2 ⟨p, hp, hpl.trans hlim.symm⟩
    · exact rank_eq_zero_iff.mp hbot.1 p hp (lt_of_limitPart_lt (hlim ▸ lt_of_le_of_ne (limitPart_mono hpz) hpl)).le

/-! ### The canonical decoder is a step shifter -/

private theorem canonicalDecoder_mono : Monotone (canonicalDecoder S K) := by
  intro a b hab
  rcases ExtOrd.cases a with rfl | rfl | ⟨y, rfl⟩
  · exact bot_le
  · rw [top_le_iff.mp hab]
  · rcases ExtOrd.cases b with rfl | rfl | ⟨y', rfl⟩
    · exact (not_ofOrd_le_bot y hab).elim
    · exact le_top
    · have hyy : y ≤ y' := ofOrd_le_ofOrd.mp hab
      by_cases hy' : y' < Ordinal.omega0 * (items S K).card
      · have hy := hyy.trans_lt hy'
        obtain ⟨hu, hlimy⟩ := blockIdx_lt hy
        obtain ⟨hu', hlimy'⟩ := blockIdx_lt hy'
        have hpmem := itemOfIdx_mem hu
        have hfp_high {u : ℕ} (h : u < (items S K).card) (h0 : finitePart (itemOfIdx S K u) ≠ 0) :
            K + 1 ≤ finitePart (itemOfIdx S K u) := (items_fp (itemOfIdx_mem h)).resolve_left h0
        have huu : ordToNat (y / Ordinal.omega0) ≤ ordToNat (y' / Ordinal.omega0) :=
          Nat.cast_le.mp ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.le_iff_le.mp
            (hlimy ▸ hlimy' ▸ limitPart_mono hyy))
        rcases Nat.lt_or_ge (ordToNat (y / Ordinal.omega0)) (ordToNat (y' / Ordinal.omega0)) with hlt | hge
        · have hpp' : blockItem S K y < blockItem S K y' := by
            rw [blockItem, blockItem, itemOfIdx, itemOfIdx, dite_eq_left (hlt.trans hu'), dite_eq_left hu']
            exact ((items S K).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hlt)
          have hhi : canonicalDecoder S K (ofOrd y) ≤
              ofOrd (if finitePart (blockItem S K y) = 0 then blockItem S K y + K else blockItem S K y) := by
            by_cases h0 : finitePart (blockItem S K y) = 0
            · rw [canonicalDecoder_interval hy h0, ite_eq_left h0]
              exact ofOrd_le_ofOrd.mpr (add_le_add_right (Nat.cast_le.mpr (min_le_right _ _)) _)
            · rw [ite_eq_right h0]
              by_cases hfp : finitePart y ≤ K
              · rw [canonicalDecoder_singLow hy h0 hfp]; exact ofOrd_le_ofOrd.mpr (decoderLow_lt (hfp_high hu h0)).le
              · rw [canonicalDecoder_singHigh hy h0 hfp]
          have hlo : ofOrd (if finitePart (blockItem S K y') = 0 then blockItem S K y'
              else decoderLow S K (blockItem S K y')) ≤ canonicalDecoder S K (ofOrd y') := by
            by_cases h0' : finitePart (blockItem S K y') = 0
            · rw [canonicalDecoder_interval hy' h0', ite_eq_left h0']; exact ofOrd_le_ofOrd.mpr le_self_add
            · rw [ite_eq_right h0']
              by_cases hfp' : finitePart y' ≤ K
              · rw [canonicalDecoder_singLow hy' h0' hfp']
              · rw [canonicalDecoder_singHigh hy' h0' hfp']; exact ofOrd_le_ofOrd.mpr (decoderLow_lt (hfp_high hu' h0')).le
          refine hhi.trans ((ofOrd_le_ofOrd.mpr ?_).trans hlo)
          split_ifs with h0 h0' h0'
          · have hl := eq_limitPart_of_fp0 h0; have hl' := eq_limitPart_of_fp0 h0'
            exact ((add_lt_add_right (Ordinal.natCast_lt_omega0 K) _).trans_le
              (hl ▸ hl' ▸ limitPart_add_omega0_le (hl.symm ▸ hl'.symm ▸ hpp'))).le
          · exact (add_le_add (eq_limitPart_of_fp0 h0 ▸ limitPart_mono hpp'.le) le_rfl).trans (le_max_left _ _)
          · exact hpp'.le
          · exact (Finset.le_sup (f := id) (show blockItem S K y ∈ (items S K).filter (· < blockItem S K y') by
              rw [Finset.mem_filter]; exact ⟨hpmem, hpp'⟩)).trans (le_max_right _ _)
        · have hueq := le_antisymm huu hge
          have hpe : blockItem S K y = blockItem S K y' := by rw [blockItem, blockItem, hueq]
          have hfyy := finitePart_le_of_le (by rw [hlimy, hlimy', hueq]) hyy
          by_cases h0 : finitePart (blockItem S K y) = 0
          · rw [canonicalDecoder_interval hy h0, canonicalDecoder_interval hy' (hpe ▸ h0), ← hpe]
            exact ofOrd_le_ofOrd.mpr (add_le_add_right (Nat.cast_le.mpr (min_le_min hfyy le_rfl)) _)
          · by_cases hfp : finitePart y ≤ K
            · by_cases hfp' : finitePart y' ≤ K
              · rw [canonicalDecoder_singLow hy h0 hfp, canonicalDecoder_singLow hy' (hpe ▸ h0) hfp', ← hpe]
              · rw [canonicalDecoder_singLow hy h0 hfp, canonicalDecoder_singHigh hy' (hpe ▸ h0) hfp', ← hpe]
                exact ofOrd_le_ofOrd.mpr (decoderLow_lt (hfp_high hu h0)).le
            · have hfp' : ¬ finitePart y' ≤ K := fun h => hfp (hfyy.trans h)
              rw [canonicalDecoder_singHigh hy h0 hfp, canonicalDecoder_singHigh hy' (hpe ▸ h0) hfp', hpe]
      · rw [canonicalDecoder_topRegion hy']; exact le_top

theorem isStepShifter_canonicalDecoder : IsStepShifter K (canonicalDecoder S K) where
  map_bot := rfl
  mono := canonicalDecoder_mono
  selfVis := by
    intro x k hk hx
    rcases ExtOrd.cases x with rfl | rfl | ⟨y, rfl⟩
    · rfl
    · rfl
    · have hfp : k ≤ finitePart y := by
        rcases (extVisibilityReplace_self_iff _ _).mp hx with h | h | ⟨α, hα, hfp⟩
        · exact (ofOrd_ne_bot y h).elim
        · exact (ofOrd_ne_top y h).elim
        · rwa [ofOrd_inj.mp hα]
      by_cases hy : y < Ordinal.omega0 * (items S K).card
      · obtain ⟨hu, -⟩ := blockIdx_lt hy
        by_cases h0 : finitePart (blockItem S K y) = 0
        · rw [canonicalDecoder_interval hy h0]
          refine (extVisibilityReplace_self_iff _ _).mpr (Or.inr (Or.inr ⟨_, rfl, ?_⟩))
          rw [← eq_limitPart_of_fp0 h0, finitePart_limitPart_add_nat]; exact le_min hfp hk
        · by_cases hfpy : finitePart y ≤ K
          · rw [canonicalDecoder_singLow hy h0 hfpy]
            exact (extVisibilityReplace_self_iff _ _).mpr (Or.inr (Or.inr ⟨_, rfl, hk.trans (le_finitePart_decoderLow _)⟩))
          · rw [canonicalDecoder_singHigh hy h0 hfpy]
            exact (extVisibilityReplace_self_iff _ _).mpr (Or.inr (Or.inr ⟨_, rfl, by
              have : K + 1 ≤ finitePart (blockItem S K y) := (items_fp (itemOfIdx_mem hu)).resolve_left h0
              omega⟩))
      · rw [canonicalDecoder_topRegion hy]; rfl
  blockwise ξ := by
    by_cases hy : limitPart ξ < Ordinal.omega0 * (items S K).card
    · have hyi (i : ℕ) : limitPart ξ + (i : Ordinal) < Ordinal.omega0 * (items S K).card :=
        (add_lt_add_right (Ordinal.natCast_lt_omega0 i) _).trans_le <| by
          have h2 := limitPart_add_omega0_le (show limitPart (limitPart ξ) < limitPart (Ordinal.omega0 * (items S K).card) by
            rwa [limitPart_idem, limitPart_omega0_mul])
          rwa [limitPart_idem, limitPart_omega0_mul] at h2
      have hbi (i : ℕ) : blockItem S K (limitPart ξ + (i : ℕ)) = blockItem S K (limitPart ξ) := by
        have hlim := (limitPart_limitPart_add_nat ξ i).trans (limitPart_idem ξ).symm
        rw [blockItem, blockItem, (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.injective hlim]
      by_cases h0 : finitePart (blockItem S K (limitPart ξ)) = 0
      · left; exact ⟨blockItem S K (limitPart ξ), h0, fun i hi => by
          rw [canonicalDecoder_interval (hyi i) (by rw [hbi i]; exact h0), hbi i, finitePart_limitPart_add_nat, min_eq_left hi]⟩
      · right; exact ⟨ofOrd (decoderLow S K (blockItem S K (limitPart ξ))),
          (extVisibilityReplace_self_iff _ _).mpr (Or.inr (Or.inr ⟨_, rfl, le_finitePart_decoderLow _⟩)),
          fun i hi => by rw [canonicalDecoder_singLow (hyi i) (by rw [hbi i]; exact h0) (by rw [finitePart_limitPart_add_nat]; exact hi), hbi i]⟩
    · right; exact ⟨⊤, extVisibilityReplace_top K K, fun i _ => canonicalDecoder_topRegion (not_lt.mpr ((not_lt.mp hy).trans le_self_add))⟩
  bot_blocks ξ _ _ hbot := by
    exfalso
    by_cases hy : ξ < Ordinal.omega0 * (items S K).card
    · by_cases h0 : finitePart (blockItem S K ξ) = 0
      · exact ofOrd_ne_bot _ (canonicalDecoder_interval hy h0 ▸ hbot)
      · by_cases hfp : finitePart ξ ≤ K
        · exact ofOrd_ne_bot _ (canonicalDecoder_singLow hy h0 hfp ▸ hbot)
        · exact ofOrd_ne_bot _ (canonicalDecoder_singHigh hy h0 hfp ▸ hbot)
    · exact top_ne_bot (canonicalDecoder_topRegion hy ▸ hbot)

/-! ### The retraction: decoding inverts encoding on tracked labels -/

theorem canonicalDecoder_canonicalNormalizer {x : ExtOrd}
    (hx : x = ⊥ ∨ x = ⊤ ∨ ∃ s ∈ S, x = ofOrd s) :
    canonicalDecoder S K (canonicalNormalizer S K x) = x := by
  rcases hx with rfl | rfl | ⟨s, hs, rfl⟩
  · rfl
  · exact canonicalDecoder_topRegion (not_lt.mpr le_self_add)
  · by_cases hfp : finitePart s ≤ K
    · have hmem := limitPart_mem_items hs hfp
      have hrk : rank S K s = idx S K (limitPart s) + 1 :=
        (rank_eq_of_forall (limitPart_le s) fun p hp hpy => item_le_block_of_le hp hfp (by rwa [decomposition])).symm.trans (rank_item hmem)
      rw [norm_affine hmem hfp, show rank S K s - 1 = idx S K (limitPart s) by omega]
      have hylt := code_add_lt_mul (Nat.cast_lt.mpr (idx_lt_card hmem)) (finitePart s)
      have hbi : blockItem S K (Ordinal.omega0 * (idx S K (limitPart s) : Ordinal) + (finitePart s : Ordinal)) = limitPart s := by
        rw [blockItem_code, itemOfIdx_idx hmem]
      rw [canonicalDecoder_interval hylt (by rw [hbi]; exact finitePart_limitPart s), hbi,
        finitePart_code, min_eq_left hfp, decomposition]
    · rw [not_le] at hfp
      have hmem : s ∈ items S K := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, by omega⟩)
      have hidx : rank S K s - 1 = idx S K s := by rw [rank_item hmem]; omega
      rw [norm_ofOrd,
        ite_eq_right (fun h => lt_irrefl s (h.2 s hmem rfl)),
        ite_eq_right (fun h => by have := h.2; omega),
        ite_eq_right (Nat.one_le_iff_ne_zero.mp (rank_pos_of_item hmem le_rfl)), hidx]
      have hylt := code_add_lt_mul (Nat.cast_lt.mpr (idx_lt_card hmem)) (K + 1)
      have hbi : blockItem S K (Ordinal.omega0 * (idx S K s : Ordinal) + ((K + 1 : ℕ) : Ordinal)) = s := by
        rw [blockItem_code, itemOfIdx_idx hmem]
      rw [canonicalDecoder_singHigh hylt (by rw [hbi]; omega) (by rw [finitePart_code]; omega), hbi]

end Transform

/-! ### The finite coded inventory, combinatorial level -/

namespace ExtOrd

noncomputable def codedAlphabet (t K : ℕ) : Finset ExtOrd :=
  insert ⊥ ((Finset.range (t + 1) ×ˢ Finset.range (K + 2)).image
    fun um => ofOrd (Ordinal.omega0 * um.1 + um.2))

theorem mem_codedAlphabet_iff {t K : ℕ} {x : ExtOrd} :
    x ∈ codedAlphabet t K ↔
      x = ⊥ ∨ ∃ u m : ℕ, u ≤ t ∧ m ≤ K + 1 ∧ x = ofOrd (Ordinal.omega0 * u + m) := by
  simp only [codedAlphabet, Finset.mem_insert, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro (rfl | ⟨⟨u, m⟩, ⟨hu, hm⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨u, m, by omega, by omega, rfl⟩
  · rintro (rfl | ⟨u, m, hu, hm, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨u, m⟩, ⟨by omega, by omega⟩, rfl⟩

theorem codedLabellings_finite (D : Type*) [Finite D] (t K : ℕ) :
    {F : D → ExtOrd | ∀ d, F d ∈ codedAlphabet t K}.Finite :=
  (show {F : D → ExtOrd | ∀ d, F d ∈ codedAlphabet t K} =
      Set.pi Set.univ fun _ : D => (codedAlphabet t K : Set ExtOrd) by ext F; simp [Set.mem_pi]) ▸
    Set.Finite.pi fun _ => (codedAlphabet t K).finite_toSet

end ExtOrd

namespace Transform

theorem canonicalNormalizer_mem_codedAlphabet {S : Finset Ordinal.{0}} {K t : ℕ}
    (ht : S.card ≤ t) (x : ExtOrd) :
    canonicalNormalizer S K x ∈ ExtOrd.codedAlphabet t K := by
  rw [ExtOrd.mem_codedAlphabet_iff]
  rcases ExtOrd.cases x with rfl | rfl | ⟨ξ, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨(items S K).card, K + 1, items_card_le.trans ht, le_rfl, rfl⟩
  · rw [norm_ofOrd]
    split_ifs with h1 h2 h3
    · exact Or.inr ⟨rank S K ξ, K, (rank_le_card ξ).trans (items_card_le.trans ht), Nat.le_succ K, rfl⟩
    · exact Or.inr ⟨rank S K ξ - 1, finitePart ξ, (Nat.sub_le _ 1).trans ((rank_le_card ξ).trans (items_card_le.trans ht)),
        h2.2.trans (Nat.le_succ K), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rank S K ξ - 1, K + 1, (Nat.sub_le _ 1).trans ((rank_le_card ξ).trans (items_card_le.trans ht)),
        le_rfl, rfl⟩

end Transform

end VaughtConjecture.Knight
