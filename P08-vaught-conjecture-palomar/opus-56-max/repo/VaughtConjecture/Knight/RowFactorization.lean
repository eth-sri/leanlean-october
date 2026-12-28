/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.RelativeLiftData
public import VaughtConjecture.Knight.BlockReading
public import VaughtConjecture.Knight.FiniteOrbitEmbedding
public import VaughtConjecture.Knight.AmbientGradeCharts

/-! # Factoring a labelling through a source that keeps an old prefix

Below a full owner, both an old source and a new labelling are read from the owner's row. Above
the first grid value reaching the common cap the new source is a fresh translate of the row.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.RowFactorization
open Transform Value ExtOrd SharpWitnessComposition FiniteOrbitEmbedding
noncomputable section

/-- Translation past `n` blocks. -/
def lift (n : ℕ) : ExtOrd → ExtOrd
  | ⊥ => ⊥
  | some ⊤ => ⊤
  | some (some a) => ofOrd (Ordinal.omega0 * n + a)

open Classical in
/-- Removal of the first `n` blocks. -/
def drop (n : ℕ) : ExtOrd → ExtOrd
  | ⊥ => ⊥
  | some ⊤ => ⊤
  | some (some a) => if Ordinal.omega0 * n ≤ a then ofOrd (a - Ordinal.omega0 * n) else ⊥

open Classical in
theorem drop_ofOrd (n : ℕ) (a : Ordinal.{0}) :
    drop n (ofOrd a) = if Ordinal.omega0 * n ≤ a then ofOrd (a - Ordinal.omega0 * n) else ⊥ :=
  rfl

theorem drop_lift (n : ℕ) (x : ExtOrd) : drop n (lift n x) = x := by
  classical
  rcases ExtOrd.cases x with rfl | rfl | ⟨a, rfl⟩
  · rfl
  · rfl
  · change drop n (ofOrd _) = _
    rw [drop_ofOrd, if_pos le_self_add, Ordinal.add_sub_cancel]

theorem drop_of_lt {n : ℕ} {x : ExtOrd} (h : x < ofOrd (Ordinal.omega0 * n)) : drop n x = ⊥ := by
  classical
  rcases ExtOrd.cases x with rfl | rfl | ⟨a, rfl⟩
  · rfl
  · exact absurd h not_top_lt
  · rw [drop_ofOrd, if_neg (not_le.mpr (ofOrd_lt_ofOrd.mp h))]

theorem lift_mono (n : ℕ) : Monotone (lift n) := fun x y h => by
  rcases ExtOrd.cases x with rfl | rfl | ⟨a, rfl⟩
  · exact bot_le
  · rw [top_le_iff.mp h]
  · rcases ExtOrd.cases y with rfl | rfl | ⟨b, rfl⟩
    exacts [absurd h (not_ofOrd_le_bot a), le_top,
      ofOrd_le_ofOrd.mpr (add_le_add_right (ofOrd_le_ofOrd.mp h) _)]

theorem drop_mono (n : ℕ) : Monotone (drop n) := fun x y h => by
  classical
  rcases ExtOrd.cases x with rfl | rfl | ⟨a, rfl⟩
  · exact bot_le
  · rw [top_le_iff.mp h]
  · rcases ExtOrd.cases y with rfl | rfl | ⟨b, rfl⟩
    · exact absurd h (not_ofOrd_le_bot a)
    · exact le_top
    · have h := ofOrd_le_ofOrd.mp h
      rw [drop_ofOrd, drop_ofOrd]
      split_ifs with ha hb hb
      exacts [ofOrd_le_ofOrd.mpr (Ordinal.sub_le.mpr (h.trans_eq
        (Ordinal.add_sub_cancel_of_le hb).symm)), absurd (ha.trans h) hb, bot_le, le_rfl]

theorem lift_evr (n : ℕ) (x : ExtOrd) (k i : ℕ) :
    lift n (extVisibilityReplace x k i) = extVisibilityReplace (lift n x) k i := by
  rcases ExtOrd.cases x with rfl | rfl | ⟨a, rfl⟩
  · rfl
  · rfl
  · have hl : limitPart (Ordinal.omega0 * n + limitPart a) = Ordinal.omega0 * n + limitPart a := by
      rw [limitPart, limitPart, ← mul_add, Ordinal.mul_div_cancel _ Ordinal.omega0_ne_zero]
    have he : Ordinal.omega0 * n + a = Ordinal.omega0 * n + limitPart a + finitePart a := by
      rw [add_assoc, limitPart_add_finitePart]
    have hf : finitePart (Ordinal.omega0 * n + a) = finitePart a := by
      rw [he, finitePart_add_nat_of_limit hl]
    change ofOrd _ = ofOrd _
    rw [visibilityReplace, visibilityReplace, hf]
    split_ifs
    · rw [ordinalReplace, ordinalReplace, he, limitPart_add_nat_of_limit hl, add_assoc]
    · rfl

theorem drop_evr (n : ℕ) (x : ExtOrd) (k i : ℕ) :
    drop n (extVisibilityReplace x k i) = extVisibilityReplace (drop n x) k i := by
  rcases le_or_gt (ofOrd (Ordinal.omega0 * n)) x with h | h
  · obtain ⟨y, rfl⟩ : ∃ y, lift n y = x := by
      rcases ExtOrd.cases x with rfl | rfl | ⟨a, rfl⟩
      exacts [absurd h (not_ofOrd_le_bot _), ⟨⊤, rfl⟩, ⟨ofOrd (a - Ordinal.omega0 * n),
        congrArg ofOrd (Ordinal.add_sub_cancel_of_le (ofOrd_le_ofOrd.mp h))⟩]
    rw [← lift_evr, drop_lift, drop_lift]
  · rw [drop_of_lt h, extVisibilityReplace_bot, drop_of_lt]
    rcases ExtOrd.cases x with rfl | rfl | ⟨a, rfl⟩
    · exact h
    · exact absurd h not_top_lt
    · rw [extVisibilityReplace_ofOrd, ofOrd_lt_ofOrd, visibilityReplace]
      split_ifs
      · have hq : a / Ordinal.omega0 < n := (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp
          (ofOrd_lt_ofOrd.mp h)
        exact code_add_lt_mul hq i
      · exact ofOrd_lt_ofOrd.mp h

theorem witness_drop {g : ℕ → ExtOrd} {τ : ExtOrd → ExtOrd} (hτ : Witness g τ) (n : ℕ) :
    Witness g fun x => τ (drop n x) where
  anti := hτ.anti
  vis := hτ.vis
  bot := hτ.bot
  mono := hτ.mono.comp (drop_mono n)
  clause5 x k hx i hi := by rw [drop_evr]; exact hτ.clause5 _ k hx i hi

theorem witness_ray {j : ℕ} {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop j) τ) (μ : Ordinal.{0})
    {ν : Ordinal.{0}} (hν : limitPart ν = ν) : Witness (gTop j) fun x => τ (ray j μ ν x) := by
  have hr := (ray_step j (μ := μ) hν).normalizedWitness
  refine ⟨hτ.anti, hτ.vis, by rw [hr.bot, hτ.bot], hτ.mono.comp hr.mono, fun x k hx i hi => ?_⟩
  by_cases hk : k ≤ j
  · rw [hr.clause5 x k (by rw [gTop_of_le hk]; exact le_top) i hi]
    exact hτ.clause5 _ k hx i hi
  · rw [gTop_of_gt (not_le.mp hk)] at hx
    rw [le_bot_iff.mp hx, extVisibilityReplace_bot]
    refine witness_bot_of_same_block hτ ?_ (le_bot_iff.mp hx)
    rcases ExtOrd.cases x with rfl | rfl | ⟨a, rfl⟩
    · rfl
    · rfl
    · have hl : limitPart (visibilityReplace a k i) = limitPart a := by
        unfold visibilityReplace
        split_ifs
        exacts [limitPart_limitPart_add_nat a i, rfl]
      rw [extVisibilityReplace_ofOrd, ray_ofOrd, ray_ofOrd, hl]
      split_ifs <;> simp only [blockFloor_bot, blockFloor_ofOrd, limitPart_add_nat_of_limit hν]

theorem drop_eq_bot {n : ℕ} {x : ExtOrd} : drop n x = ⊥ ↔ x < ofOrd (Ordinal.omega0 * n) := by
  refine ⟨fun h => not_le.mp fun hx => ?_, drop_of_lt⟩
  classical
  rcases ExtOrd.cases x with rfl | rfl | ⟨a, rfl⟩
  · exact not_ofOrd_le_bot _ hx
  · exact top_ne_bot h
  · rw [drop_ofOrd, if_pos (ofOrd_le_ofOrd.mp hx)] at h
    exact ofOrd_ne_bot _ h

theorem le_lift (n : ℕ) {x : ExtOrd} (hx : x ≠ ⊥) : ofOrd (Ordinal.omega0 * n) ≤ lift n x := by
  rcases ExtOrd.cases x with rfl | rfl | ⟨a, rfl⟩
  exacts [absurd rfl hx, le_top, ofOrd_le_ofOrd.mpr le_self_add]

open Classical in
/-- Keep a witness on a closed initial part and translate the rest past its values. -/
theorem bounded_threshold {j n : ℕ} {α : ExtOrd → ExtOrd} (hα : Witness (gTop j) α)
    {P : ExtOrd → Prop} (hd : ∀ {x y}, x ≤ y → P y → P x)
    (hc : ∀ x k i, k ≤ j → i ≤ k → (P (extVisibilityReplace x k i) ↔ P x)) (h0 : P ⊥)
    (hb : ∀ x, P x → α x ≤ ofOrd (Ordinal.omega0 * n)) :
    BoundedMap j fun x => if P x then α x else lift n x where
  bot := (if_pos h0).trans hα.bot
  mono x y h := by
    dsimp only
    split_ifs with hx hy hy
    exacts [hα.mono h, (hb x hx).trans (le_lift n fun h => hy (h ▸ h0)), absurd (hd h hy) hx,
      lift_mono n h]
  comm x k i hk hi := by
    simp only [hc x k i hk hi]
    split_ifs
    exacts [(boundedMap_of_witness hα).comm x k i hk hi, lift_evr n x k i]

theorem ray_of_lt {j : ℕ} {μ ν : Ordinal.{0}} {x : ExtOrd} (h : x < ofOrd μ) :
    ray j μ ν x = ⊥ := by
  classical
  rcases ExtOrd.cases x with rfl | rfl | ⟨a, rfl⟩
  · rfl
  · exact absurd h not_top_lt
  · rw [ray_ofOrd, if_pos ((limitPart_le a).trans_lt (ofOrd_lt_ofOrd.mp h))]

theorem ray_of_ge {j : ℕ} {μ ν : Ordinal.{0}} (hμ : limitPart μ = μ) {x : ExtOrd}
    (h : ofOrd μ ≤ x) : ∃ i ≤ j, ray j μ ν x = ofOrd (ν + i) ∧ ofOrd (μ + i) ≤ x := by
  classical
  rcases ExtOrd.cases x with rfl | rfl | ⟨a, rfl⟩
  · exact absurd h (not_ofOrd_le_bot _)
  · exact ⟨j, le_rfl, rfl, le_top⟩
  · have hl := limitPart_mono (ofOrd_le_ofOrd.mp h)
    rw [hμ] at hl
    rw [ray_ofOrd, if_neg (not_lt.mpr hl)]
    split_ifs with he
    · refine ⟨_, min_le_right _ _, rfl, ofOrd_le_ofOrd.mpr ?_⟩
      conv_rhs => rw [← limitPart_add_finitePart a, he]
      exact add_le_add_right (Nat.cast_le.mpr (min_le_left _ _)) _
    · refine ⟨j, le_rfl, rfl, ofOrd_le_ofOrd.mpr (le_trans ?_ (limitPart_le a))⟩
      exact (add_nat_lt_of_lt_limit hμ (limitPart_idem a) (lt_of_le_of_ne hl (Ne.symm he)) j).le

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A} {sem : Semantics D}

theorem exists_factorization (hsem : sem.IsConsistent) (c : Cell D)
    {s p : D.below (D.cell c) → ExtOrd} (m : ℕ) (hs : RespectsSemanticsBelow sem (D.cell c) s)
    (hp : RespectsSemanticsBelow sem (D.cell c) p) (hcode : ∀ e, s e = ⊥ ∨ ∃ b i : ℕ,
      b ≤ m ∧ i ≤ D.grade c ∧ s e = ofOrd (Ordinal.omega0 * b + i)) {σ : ExtOrd → ExtOrd}
    {γ : ExtOrd} (hσ : Witness (gTop (D.grade c)) σ) (hγ : SelfVis (D.grade c) γ) (hpos : ⊥ < γ)
    (hpc : γ < p ⟨c, GradedLe.refl _⟩) (hface : ∀ e, min (σ (s e)) γ = min (p e) γ) :
    ∃ (b : ℕ) (f : D.below (D.cell c) → ExtOrd) (ν : ExtOrd → ExtOrd), b ≤ m ∧
      (∀ b' < b, σ (ofOrd (Ordinal.omega0 * b' + D.grade c)) < γ) ∧
      RespectsSemanticsBelow sem (D.cell c) f ∧ Witness (gTop (D.grade c)) ν ∧
      (∀ x, ν x ≤ p ⟨c, GradedLe.refl _⟩) ∧
      (∀ e, ν (f e) = min (p e) (p ⟨c, GradedLe.refl _⟩)) ∧
      (∀ e, min (f e) (ofOrd (Ordinal.omega0 * b + D.grade c)) =
        min (s e) (ofOrd (Ordinal.omega0 * b + D.grade c))) ∧
      γ ≤ ν (ofOrd (Ordinal.omega0 * b + D.grade c)) ∧ ∀ x, min (ν x) γ = min (σ x) γ := by
  classical
  have hj : 1 ≤ D.grade c := D.grade_pos c
  generalize hgr : D.grade c = j at *
  let o : D.below (D.cell c) := ⟨c, GradedLe.refl _⟩
  obtain ⟨α, hα, -, hαr⟩ := exists_bounded_exact_capped_witness (E := sem.E c)
    (grade := fun d : D.below (D.cell c) => D.grade d.1) (p := s) (c := o) (fun d => d.2.2)
    (hs.orderly o).symm (hs.locality o)
  obtain ⟨π, hπ, hπb, hπr⟩ := exists_bounded_exact_capped_witness (E := sem.E c)
    (grade := fun d : D.below (D.cell c) => D.grade d.1) (p := p) (c := o) (fun d => d.2.2)
    (hp.orderly o).symm (hp.locality o)
  simp only [show D.grade o.1 = j from hgr] at hα hπ
  have hσo : γ ≤ σ (s o) := min_eq_right_iff.mp ((hface o).trans (min_eq_right hpc.le))
  have hso' : SelfVis j (s o) := hgr ▸ (hs.orderly o).symm
  have hge {e} (h : γ ≤ σ (s e)) : γ ≤ π (sem.E c e) := by
    rw [hπr]
    exact le_min (min_eq_right_iff.mp ((hface e).symm.trans (min_eq_right h))) hpc.le
  have hlt {e} (h : σ (s e) < γ) : σ (s e) = π (sem.E c e) := by
    rw [hπr, AmbientGradeCharts.eq_of_cap_below (hface e).symm h, min_eq_left (h.trans hpc).le]
  obtain ⟨b₀, hb₀, hso⟩ : ∃ b ≤ m, s o = ofOrd (Ordinal.omega0 * b + j) := by
    rcases hcode o with h | ⟨b, i, hb, hi, h⟩
    · rw [h, hσ.bot] at hσo; exact absurd hpos (not_lt.mpr hσo)
    · rw [h, selfVis_ofOrd_iff, finitePart_mul_add] at hso'
      exact ⟨b, hb, by rw [h, le_antisymm hi hso']⟩
  have hex : ∃ b : ℕ, γ ≤ σ (ofOrd (Ordinal.omega0 * b + j)) := ⟨b₀, hso ▸ hσo⟩
  obtain ⟨b, hb, hmin⟩ : ∃ b : ℕ, γ ≤ σ (ofOrd (Ordinal.omega0 * b + j)) ∧
      ∀ b' < b, σ (ofOrd (Ordinal.omega0 * b' + j)) < γ :=
    ⟨_, Nat.find_spec hex, fun _ h => not_le.mp (Nat.find_min hex h)⟩
  have hbo : b ≤ b₀ := not_lt.mp fun h => not_lt.mpr hσo (hso ▸ hmin b₀ h)
  have hgr' {b b' : ℕ} (h : b ≤ b') {i i' : ℕ} (hi : i ≤ i') :
      ofOrd (Ordinal.omega0 * b + i) ≤ ofOrd (Ordinal.omega0 * b' + i') :=
    ofOrd_le_ofOrd.mpr (add_le_add (by gcongr) (Nat.cast_le.mpr hi))
  have hδo : ofOrd (Ordinal.omega0 * b + j) ≤ s o := hso ▸ hgr' hbo le_rfl
  have hbδ : ofOrd (Ordinal.omega0 * b) ≤ ofOrd (Ordinal.omega0 * b + j) :=
    ofOrd_le_ofOrd.mpr le_self_add
  have hKδ : ofOrd (Ordinal.omega0 * b + j) < ofOrd (Ordinal.omega0 * (m + 1 : ℕ)) :=
    ofOrd_lt_ofOrd.mpr (code_add_lt_mul (Nat.cast_lt.mpr (by omega)) j)
  have hlow {e} (h : s e < ofOrd (Ordinal.omega0 * b)) : σ (s e) < γ := by
    rcases hcode e with h' | ⟨b', i, _, hi, h'⟩
    · rw [h', hσ.bot]; exact hpos
    · rw [h'] at h ⊢
      refine (hσ.mono (hgr' le_rfl hi)).trans_lt (hmin b' (not_le.mp fun hb' => h.not_ge ?_))
      simpa using hgr' hb' (Nat.zero_le i)
  suffices H : ∃ (P : ExtOrd → Prop) (l : ExtOrd → ExtOrd), (∀ {x y}, x ≤ y → P y → P x) ∧
      (∀ x k i, k ≤ j → i ≤ k → (P (extVisibilityReplace x k i) ↔ P x)) ∧ P ⊥ ∧
      (∀ x, P x → α x ≤ ofOrd (Ordinal.omega0 * b + j)) ∧ Witness (gTop j) l ∧ (∀ x, l x ≤ p o) ∧
      (∀ e, P (sem.E c e) → max (min (σ (α (sem.E c e))) γ) (l (α (sem.E c e))) = π (sem.E c e)) ∧
      (∀ e, ¬ P (sem.E c e) → ofOrd (Ordinal.omega0 * b + j) ≤ s e ∧ ∀ x, l x ≤ π (sem.E c e)) ∧
      ∀ x, min (l x) γ ≤ σ x by
    obtain ⟨P, l, hd, hc, h0, hPδ, hl, hlb, hP, hnP, hlc⟩ := H
    have hμ := bounded_threshold (n := m + 1) hα hd hc h0 fun x hx => (hPδ x hx).trans hKδ.le
    have hE {e} (h : ¬ P (sem.E c e)) : sem.E c e ≠ ⊥ := fun he => h (he ▸ h0)
    refine ⟨b, _, fun x => max (min (σ x) γ) (max (l x) (π (drop (m + 1) x))), hbo.trans hb₀, hmin,
      map_respects_of_same_bottom_pattern (hsem c) hs (fun d => d.2.2) (hgr.symm ▸ hμ) fun e => ?_,
      (FreeDiagonal.clip_witness hσ hγ).max (hl.max (witness_drop hπ _)), fun x => max_le
        ((min_le_right _ _).trans hpc.le) (max_le (hlb x) (hπb _)), fun e => ?_, fun e => ?_,
      le_max_of_le_left (le_min hb le_rfl), fun x => le_antisymm (le_min ?_ (min_le_right _ _))
        (le_min (le_max_left _ _) (min_le_right _ _))⟩
    · split_ifs with h
      · rw [hαr, min_eq_bot]
        exact or_iff_left (ne_of_gt ((bot_lt_ofOrd _).trans_le hδo))
      · refine iff_of_false (fun h' => ?_) (ne_of_gt ((bot_lt_ofOrd _).trans_le (hnP e h).1))
        exact ofOrd_ne_bot _ (le_bot_iff.mp ((le_lift _ (hE h)).trans_eq h'))
    · rw [← hπr]
      dsimp only
      split_ifs with h
      · rw [drop_of_lt ((hPδ _ h).trans_lt hKδ), hπ.bot, max_bot_right]
        exact hP e h
      · rw [drop_lift, max_eq_right ((hnP e h).2 _), max_eq_right ((min_le_right _ _).trans
          (hge (hb.trans (hσ.mono (hnP e h).1))))]
    · split_ifs with h
      · rw [hαr, min_assoc, min_eq_right hδo]
      · rw [min_eq_right (hKδ.le.trans (le_lift _ (hE h))), min_eq_right (hnP e h).1]
    · dsimp only
      by_cases hx : x < ofOrd (Ordinal.omega0 * (m + 1 : ℕ))
      · rw [drop_of_lt hx, hπ.bot, max_bot_right, min_max_distrib_right, min_assoc, min_self]
        exact max_le (min_le_left _ _) (hlc x)
      · exact (min_le_right _ _).trans (hb.trans (hσ.mono (hKδ.le.trans (not_lt.mp hx))))
  have hread {e} (h : α (sem.E c e) < ofOrd (Ordinal.omega0 * b)) :
      min (σ (α (sem.E c e))) γ = π (sem.E c e) := by
    have hs' : α (sem.E c e) = s e := by
      rw [hαr] at h ⊢
      exact min_eq_left ((min_lt_iff.mp h).resolve_right (not_lt.mpr (hbδ.trans hδo))
        |>.le.trans (hbδ.trans hδo))
    rw [hs'] at h ⊢
    rw [min_eq_left (hlow h).le, hlt (hlow h)]
  by_cases hcase : ∃ e, ofOrd (Ordinal.omega0 * b) ≤ s e ∧ s e < ofOrd (Ordinal.omega0 * b + j)
  · obtain ⟨e₀, h₁, h₂⟩ := hcase
    have hmid {e} (h₁ : ofOrd (Ordinal.omega0 * b) ≤ s e) (h₂ : s e < ofOrd (Ordinal.omega0 * b + j)) :
        ∃ i < j, s e = ofOrd (Ordinal.omega0 * b + i) := by
      rcases hcode e with h | ⟨b', i, _, hi, h⟩
      · exact absurd (h ▸ h₁) (not_ofOrd_le_bot _)
      rw [h] at h₁ h₂ ⊢
      obtain rfl : b' = b := by
        refine le_antisymm (not_lt.mp fun hb' => h₂.not_ge ?_) (not_lt.mp fun hb' => h₁.not_gt ?_)
        · exact ofOrd_le_ofOrd.mpr
            ((code_add_lt_mul (Nat.cast_lt.mpr hb') j).le.trans le_self_add)
        · exact ofOrd_lt_ofOrd.mpr (code_add_lt_mul (Nat.cast_lt.mpr hb') i)
      exact ⟨i, Nat.cast_lt.mp ((add_lt_add_iff_left _).mp (ofOrd_lt_ofOrd.mp h₂)), rfl⟩
    have hαs {e} (h : s e < ofOrd (Ordinal.omega0 * b + j)) : α (sem.E c e) = s e :=
      (hαr e).trans (min_eq_left (h.le.trans hδo))
    obtain ⟨i₀, hi₀, hs₀⟩ := hmid h₁ h₂
    have hα' := boundedMap_of_witness hα
    have hfb (i : ℕ) : finitePart (Ordinal.omega0 * b + i) = i := finitePart_mul_add b i
    have hlb' (i : ℕ) : limitPart (Ordinal.omega0 * b + i) = Ordinal.omega0 * b := limitPart_mul_add b i
    have hproper {x : ExtOrd} {i : ℕ} (hi : i < j) (h : α x = ofOrd (Ordinal.omega0 * b + i)) :
        ∃ t, x = ofOrd t := by
      rcases ExtOrd.cases x with rfl | rfl | ht
      · exact absurd (h.symm.trans hα.bot) (ofOrd_ne_bot _)
      · have hv := (hα'.comm ⊤ j j le_rfl le_rfl).symm
        rw [extVisibilityReplace_top, h] at hv
        exact absurd ((selfVis_ofOrd_iff.mp hv).trans_eq (hfb i)) (not_le.mpr hi)
      · exact ht
    obtain ⟨t₀, ht₀⟩ := hproper hi₀ ((hαs h₂).trans hs₀)
    have hα₀ : α (ofOrd t₀) = ofOrd (Ordinal.omega0 * b + i₀) := ht₀ ▸ (hαs h₂).trans hs₀
    have hft := (read_finitePart hα' hα₀ (by rwa [hfb])).1
    set B := limitPart t₀
    have hB : limitPart B = B := limitPart_idem t₀
    have hαB (i : ℕ) (hi : i ≤ j) : α (ofOrd (B + i)) = ofOrd (Ordinal.omega0 * b + i) := by
      have h := hα'.comm (ofOrd t₀) j i le_rfl hi
      rwa [extVisibilityReplace_of_finitePart_lt hft, hα₀,
        extVisibilityReplace_of_finitePart_lt (by rwa [hfb]), hlb'] at h
    have huniq {x : ExtOrd} {i : ℕ} (hi : i < j) (h : α x = ofOrd (Ordinal.omega0 * b + i)) :
        x = ofOrd (B + i) := by
      obtain ⟨t, rfl⟩ := hproper hi h
      have hf := (read_finitePart hα' h (by rwa [hfb])).2
      have hl := strip_unique_of_read hα' h hα₀ (by rwa [hfb]) (by rwa [hfb]) (by rw [hlb', hlb'])
      rw [← limitPart_add_finitePart t, hf, hfb, hl]
    have hαlt {x : ExtOrd} (h : x < ofOrd (B + j)) : α x < ofOrd (Ordinal.omega0 * b + j) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rcases ExtOrd.cases x with rfl | rfl | ⟨t, rfl⟩
      · exact hα.bot.trans_lt (bot_lt_ofOrd _)
      · exact absurd h not_top_lt
      · rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at h ⊢
        refine ((hα.mono (ofOrd_le_ofOrd.mpr (Order.lt_add_one_iff.mp (ofOrd_lt_ofOrd.mp h)))).trans_eq
          (hαB n n.le_succ)).trans_lt (ofOrd_lt_ofOrd.mpr (Order.lt_add_one_iff.mpr le_rfl))
    refine ⟨fun x => x ≤ ofOrd (B + j), fun x => π (ray j (Ordinal.omega0 * b) B x),
      fun h hy => h.trans hy, fun x k i hk hi => replace_le_visible_cut_iff (selfVis_ofOrd_iff.mpr
        (finitePart_add_nat_of_limit hB j).ge) hk hi, bot_le,
      fun x hx => (hα.mono hx).trans_eq (hαB j le_rfl), witness_ray hπ _ hB, fun _ => hπb _,
      fun e he => ?_, fun e he => ⟨(hαB j le_rfl).ge.trans ((hα.mono (not_le.mp he).le).trans
        ((hαr e).trans_le (min_le_left _ _))), fun x => hπ.mono ((ray_le _ _ _ _).trans
          (not_le.mp he).le)⟩, fun x => ?_⟩
    · dsimp only
      by_cases h : α (sem.E c e) < ofOrd (Ordinal.omega0 * b)
      · rw [ray_of_lt h, hπ.bot, max_bot_right]
        exact hread h
      obtain ⟨i, hi, hαi, hEi⟩ : ∃ i ≤ j, α (sem.E c e) = ofOrd (Ordinal.omega0 * b + i) ∧
          sem.E c e = ofOrd (B + i) := by
        rcases he.lt_or_eq with he | he
        · have hy := hαlt he
          have hse : α (sem.E c e) = s e := hαs <| (min_lt_iff.mp ((hαr e).symm.trans_lt hy)).resolve_right
            (not_lt.mpr hδo)
          rw [hse] at h hy ⊢
          obtain ⟨i, hi, h'⟩ := hmid (not_lt.mp h) hy
          exact ⟨i, hi.le, h', huniq hi (hse.trans h')⟩
        · exact ⟨j, le_rfl, he ▸ hαB j le_rfl, he⟩
      rw [show ray j (Ordinal.omega0 * b) B (α (sem.E c e)) = sem.E c e by
        rw [hαi, ray_at j (limitPart_mul_nat b) hi, hEi], hπr]
      refine max_eq_right (le_min ((min_le_min_right _ (hσ.mono ((hαr e).trans_le
        (min_le_left _ _)))).trans ((hface e).trans_le (min_le_left _ _)))
          ((min_le_right _ _).trans hpc.le))
    · dsimp only
      by_cases hx : x < ofOrd (Ordinal.omega0 * b)
      · rw [ray_of_lt hx, hπ.bot]
        exact (min_le_left _ _).trans bot_le
      obtain ⟨i, hi, hr, hix⟩ := ray_of_ge (j := j) (ν := B) (limitPart_mul_nat b) (not_lt.mp hx)
      have hσ' {i : ℕ} (hi : i ≤ j) := (boundedMap_of_witness hσ).comm (s e₀) j i le_rfl hi
      simp only [hs₀, extVisibilityReplace_of_finitePart_lt ((hfb i₀).trans_lt hi₀), hlb'] at hσ'
      rcases le_or_gt γ (σ (s e₀)) with hv | hv
      · refine (min_le_right _ _).trans (le_trans ?_ (hσ.mono (not_lt.mp hx)))
        have h := hσ' (Nat.zero_le j)
        rw [Nat.cast_zero, add_zero] at h
        exact h ▸ le_extVisibilityReplace_of_selfVis_le hγ (hs₀ ▸ hv)
      · refine (min_le_left _ _).trans (le_trans (le_of_eq ?_) (hσ.mono hix))
        have h := (boundedMap_of_witness hπ).comm (sem.E c e₀) j i le_rfl hi
        rw [← hlt hv, ht₀, extVisibilityReplace_of_finitePart_lt hft, hs₀] at h
        rw [hr, h, hσ' hi]
  · refine ⟨fun x => drop b (α x) = ⊥, fun _ => ⊥, fun h hy => le_bot_iff.mp
      ((drop_mono b (hα.mono h)).trans_eq hy), fun x k i hk hi => ?_, ?_, fun x hx =>
        (drop_eq_bot.mp hx).le.trans hbδ, MixedGradeInterpolation.zero_witness j, fun _ => bot_le,
      fun e he => ?_, fun e he => ⟨?_, fun _ => bot_le⟩, fun x => (min_le_left _ _).trans bot_le⟩
    · dsimp only
      rw [(boundedMap_of_witness hα).comm x k i hk hi, drop_evr, evr_eq_bot_iff]
    · exact (congrArg _ hα.bot).trans rfl
    · rw [max_bot_right]; exact hread (drop_eq_bot.mp he)
    · refine not_lt.mp fun h => hcase ⟨e, ?_, h⟩
      exact (not_lt.mp (mt drop_eq_bot.mpr he)).trans ((hαr e).trans_le (min_le_left _ _))

end
end VaughtConjecture.Knight.RowFactorization
