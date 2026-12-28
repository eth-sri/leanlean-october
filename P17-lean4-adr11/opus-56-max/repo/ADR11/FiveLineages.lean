module

public import ADR11.FourLineages

/-! # Five lineages -/

@[expose] public section

namespace ADR11

open Finset
variable {X : Type*} [Fintype X] [DecidableEq X] {σ σ' : SpeciesTree X} {s : Fin 5 → X}

/-- The traces that make the gene tree `01|2|34` more likely than the minimum. -/
def Bad (P : Finset (Fin 5)) : Prop := #P ≤ 3 ∧ ({0, 1} ⊆ P ∨ {3, 4} ⊆ P) ∨ P = {2}ᶜ

noncomputable def MM (σ : SpeciesTree X) (s : Fin 5 → X) : ℝ := 5 * Om σ s 3 univ + Om σ s 4 univ

abbrev Lam (P Q : Finset (Fin 5)) : Prop := P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q

theorem four_unique {P Q : Finset (Fin 5)} (hP : P ∈ tc σ s) (hQ : Q ∈ tc σ s) (h : 3 ≤ #P) (h' : #P = #Q) : P = Q :=
  (show ∀ P Q : Finset (Fin 5), 3 ≤ #P → #P = #Q → Lam P Q → P = Q by decide +kernel) P Q h h' (nested hP hQ)

/-- The outgroup constant of the test function for the gene tree with middle leaf `a`. -/
theorem quad_x (a : Fin 5) {P : Finset (Fin 5)} (hP : P ∈ tc σ s) (h : #P = 4) : (if #P = 4 then if a ∈ P then -1 else 4 else 0 : ℤ) = if {a}ᶜ ∈ tc σ s then 4 else -1 := by
  by_cases h1 : {a}ᶜ ∈ tc σ s
  · rw [four_unique hP h1 (by omega) (by simp [h, card_compl])]
    simp [h1, card_compl]
  · have := (show ∀ a (P : Finset (Fin 5)), #P = 4 → (a ∈ P ↔ P ≠ {a}ᶜ) by decide +kernel) a P h
    simp [h, h1, this, show P ≠ {a}ᶜ by rintro rfl; exact h1 hP]

/-- The total length of the edges with `k` lineages below them. -/
noncomputable abbrev tk (σ : SpeciesTree X) (s : Fin 5 → X) (k : ℕ) : ℝ := T σ s fun P => if #P = k then 1 else 0

theorem tk_zero {k : ℕ} : tk σ s k = 0 ↔ ∀ P ∈ tc σ s, #P ≠ k := by
  rw [tk, T_eq_zero fun P => by positivity]
  simp

theorem Om4 : Om σ s 4 univ = Om σ s 3 univ * Real.exp (-(6 * tk σ s 4)) := by
  rw [Om_eq, Om_eq, ← Real.exp_add, ← neg_add, T_lin ![1, 6] ![fun P => if #P ≤ 3 then (#P).choose 2 else 0, fun P => if #P = 4 then 1 else 0] (by decide +kernel)]
  simp [Fin.sum_univ_succ]

theorem Om_lt (σ : SpeciesTree X) (s : Fin 5 → X) : Om σ s 4 univ ≤ Om σ s 3 univ ∧ (Om σ s 4 univ = Om σ s 3 univ ↔ ∀ P ∈ tc σ s, #P ≠ 4) := by
  have h : 0 < Om σ s 3 univ := Real.exp_pos _
  have h1 : 0 ≤ tk σ s 4 := T_nonneg fun P => by positivity
  rw [Om4, mul_eq_left₀ h.ne', ← tk_zero, Real.exp_eq_one_iff]
  exact ⟨mul_le_of_le_one_right h.le (Real.exp_le_one_iff.2 (by linarith)), by simp⟩

theorem quintet (σ : SpeciesTree X) (s : Fin 5 → X) : MM σ s ≤ 90 * σ.unrootedDist s (U5 2 3) ∧
    (90 * σ.unrootedDist s (U5 2 3) = MM σ s ↔ ∀ P ∈ tc σ s, ¬ Bad P) := by
  obtain ⟨w, h1, -, h3, h2, h6, h7⟩ := key σ s (m := 3) (by simp) (by simp)
  obtain ⟨h4, h5⟩ := Om_lt σ s
  let r F : ℝ := if F = F0 _ then 0 else w F * wt (O5 2 3) c5 F
  have h8 : ∑ F, w F * wt (O5 2 3) c5 F = 6 * Om σ s 3 univ + ∑ F, r F := by
    have h0 F : w F * wt (O5 2 3) c5 F = (if F = F0 _ then w F * 6 else 0) + r F := by
      simp only [r]
      split_ifs with h
      · rw [h, (by decide +kernel : wt (O5 2 3) c5 (F0 _) = 6)]; simp
      · simp
    rw [sum_congr rfl fun F _ => h0 F, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), h3, mul_comm]
  have hr F : 0 ≤ r F := by
    simp only [r, wt, c5]
    have := h1 F
    split_ifs <;> simp <;> positivity
  have h9 := sum_nonneg fun F (_ : F ∈ univ) => hr F
  have h10 : ∑ F, r F = 0 ↔ ∀ P ∈ tc σ s, #P ≤ 3 → ¬ ({0, 1} ⊆ P ∨ {3, 4} ⊆ P) := by
    rw [sum_eq_zero_iff_of_nonneg fun F _ => hr F]
    refine ⟨fun h P hP h' hp => ?_, fun h F _ => ?_⟩
    · have key a b (hab : a ≠ b) (h11 : 0 < wt (O5 2 3) c5 (insert {a, b} (F0 _)) ∧ insert {a, b} (F0 _) ≠ F0 (Fin 5)) (hp : {a, b} ⊆ P) : False := by
        have := h _ (mem_univ (insert {a, b} (F0 _)))
        rw [show r _ = _ from ite_eq_right h11.2] at this
        exact (mul_pos (h6 P hP h' a (hp (by simp)) b (hp (by simp)) hab) (Int.cast_pos.2 h11.1)).ne' this
      exact hp.elim (key 0 1 (by decide) (by decide +kernel)) (key 3 4 (by decide) (by decide +kernel))
    · simp only [r]
      split_ifs with h11
      · rfl
      by_cases h12 : w F = 0
      · simp [h12]
      obtain ⟨h13, h14⟩ := h2 F h12
      obtain ⟨⟨C, hC, h15⟩, -⟩ := F0_lt h13 h11
      obtain ⟨-, P, hP, h16, h17⟩ := h14 C hC h15
      rw [wt, ite_eq_right fun h' => h P hP h16 ((show ∀ C P : Finset (Fin 5), C ∈ O5 2 3 → C ⊆ P → #P ≤ 3 → {0, 1} ⊆ P ∨ {3, 4} ⊆ P by decide +kernel) C P
        ((h' C hC).resolve_left h15) h17 h16), Int.cast_zero, mul_zero]
  have h13 : (∀ P ∈ tc σ s, ¬ Bad P) ↔ ∑ F, r F = 0 ∧ {2}ᶜ ∉ tc σ s := by
    rw [h10]
    simp only [Bad]
    grind
  have h7 := h7 test5 _ fun P => quad_x 2
  rw [h13, MM]
  push_cast [h8] at h7
  by_cases h11 : {2}ᶜ ∈ tc σ s <;> simp only [h11, ite_true, ite_false, not_true, not_false_iff, and_true, and_false, iff_false] at h7 ⊢
  · have := h4.lt_of_ne fun h => h5.1 h _ h11 rfl
    exact ⟨by linarith, fun h => by linarith⟩
  · exact ⟨by linarith, fun h => by linarith, fun h => by linarith⟩

theorem inner_eq {s : Fin 4 → X} (h : σ.unrootedDist s U4 = σ'.unrootedDist s U4) : J σ s = J σ' s := by
  have h1 := quartet σ s
  rw [h, quartet σ' s] at h1
  have o {σ : SpeciesTree X} (h : J σ s ≠ 0) : Om σ s 2 univ = Real.exp (-J σ s) := one_J (i := 0) h
  have e (σ : SpeciesTree X) : Om σ s 2 univ ≤ 1 ∧ (J σ s ≠ 0 → Om σ s 2 univ < 1) := by
    refine ⟨?_, fun h => ?_⟩
    · rw [Om_eq, Real.exp_le_one_iff, neg_nonpos]
      exact T_nonneg fun P => by positivity
    · rw [o h, Real.exp_lt_one_iff, neg_lt_zero]
      exact J_nonneg.lt_of_ne h.symm
  have h2 := e σ
  have h3 := e σ'
  split_ifs at h1 with h4 h5 h5
  · rw [h4, h5]
  · linarith [h2.2 h5]
  · linarith [h3.2 h4]
  · rw [o h4, o h5] at h1
    exact neg_injective (Real.exp_injective (by linarith))

theorem split_eq {s : Fin 5 → X} (h : σ.unrootedDist s = σ'.unrootedDist s) : l σ s {2, 3} + l σ s {0, 1, 4} = l σ' s {2, 3} + l σ' s {0, 1, 4} := by
  let ι : Fin 5 → Fin 4 → Fin 5 := ![![2, 3, 0, 1], ![0, 1, 2, 4], ![2, 4, 1, 3], ![1, 3, 0, 4], ![0, 4, 2, 3]]
  have key (σ : SpeciesTree X) : l σ s {2, 3} + l σ s {0, 1, 4} = (∑ i : Fin 5, ((-1) ^ (i : ℕ) : ℤ) * J σ (s ∘ ι i)) / 2 := by
    simp only [J, T_comp]
    rw [← T_lin (f := fun P => ∑ i : Fin 5, (-1) ^ (i : ℕ) * jj (pl (ι i) P)) _ _ fun _ => rfl,
      T_lin (f := fun P => ∑ i : Fin 5, (-1) ^ (i : ℕ) * jj (pl (ι i) P)) ![2, 2] ![fun Q => if Q = {2, 3} then 1 else 0, fun Q => if Q = {0, 1, 4} then 1 else 0] (by decide +kernel)]
    simp
    ring
  rw [key, key]
  simp only [fun i => inner_eq (congrFun (unrooted_res ((show ∀ i, (ι i).Injective by decide) i) h) U4)]

instance (P : Finset (Fin 5)) : Decidable (Bad P) := by unfold Bad; infer_instance

theorem Om_perm {e : Fin 5 → Fin 5} (he : e.Injective) (m : ℕ) : Om σ (s ∘ e) m univ = Om σ s m univ := by simp only [Om_eq, T_comp, card_pl he]

/-- Gene trees attaining the minimal probability for one species tree attain it for the other. -/
theorem nice (h : σ.unrootedDist s = σ'.unrootedDist s) {e₁ e₂ : Fin 5 → Fin 5} (he₁ : e₁.Injective) (he₂ : e₂.Injective)
    (h₁ : ∀ P ∈ tc σ s, ¬ Bad (pl e₁ P)) (h₂ : ∀ P ∈ tc σ' s, ¬ Bad (pl e₂ P)) : MM σ s = MM σ' s ∧ ∀ P ∈ tc σ s, ¬ Bad (pl e₂ P) := by
  have q (σ : SpeciesTree X) {e} (he : e.Injective) := quintet σ (s ∘ e)
  simp only [MM, tc_comp, forall_mem_image] at q ⊢
  have h3 := (q σ he₁).2.2 h₁
  have h4 := (q σ' he₂).2.2 h₂
  have h5 := (q σ he₂).1
  have h6 := (q σ' he₁).1
  rw [← (q σ he₂).2]
  rw [unrooted_res he₁ h] at h3
  rw [unrooted_res he₂ h] at h5 ⊢
  simp only [Om_perm he₁, Om_perm he₂] at *
  constructor <;> linarith

/-- If one of two gene trees is minimal for `σ'` but neither is for `σ`, the distributions differ. -/
theorem switch (h : σ.unrootedDist s = σ'.unrootedDist s) {e₀ : Fin 5 → Fin 5} (e₁ e₂ : Fin 5 → Fin 5) (he : e₀.Injective ∧ e₁.Injective ∧ e₂.Injective)
    (h₀ : ∀ P ∈ tc σ s, ¬ Bad (pl e₀ P)) {R : Finset (Fin 5) → Prop} (hR : ∀ P ∈ tc σ' s, R P)
    (hd : ∀ P Q, R P → R Q → Lam P Q → Bad (pl e₁ P) → ¬ Bad (pl e₂ Q)) {P : Finset (Fin 5)} (hP : P ∈ tc σ s) (hb : Bad (pl e₁ P) ∧ Bad (pl e₂ P)) : False := by
  by_cases h1 : ∀ P ∈ tc σ' s, ¬ Bad (pl e₁ P)
  · exact (nice h he.1 he.2.1 h₀ h1).2 P hP hb.1
  · push Not at h1
    obtain ⟨Q, hQ, h1⟩ := h1
    exact (nice h he.1 he.2.2 h₀ fun R hR' => hd Q R (hR Q hQ) (hR R hR') (nested hQ hR') h1).2 P hP hb.2

theorem l_ne {P : Finset (Fin 5)} : l σ s P ≠ 0 ↔ P ∈ tc σ s := by
  rw [Ne, T_eq_zero fun P => by positivity]
  simp

theorem l_nonneg (P : Finset (Fin 5)) : 0 ≤ l σ s P := T_nonneg fun P => by positivity

theorem triple_nice (hQ : {0, 1, 4} ∈ tc σ s) : ∀ P ∈ tc σ s, ¬ Bad (pl ![2, 0, 1, 3, 4] P) := fun P hP =>
  (show ∀ P, Lam P {0, 1, 4} → ¬ Bad (pl ![2, 0, 1, 3, 4] P) by decide +kernel) P (nested hP hQ)

theorem stepA (h : σ.unrootedDist s = σ'.unrootedDist s) (hQ : {0, 1, 4} ∈ tc σ s) : {0, 1, 4} ∈ tc σ' s := by
  by_contra hQ'
  have h1 : {2, 3} ∈ tc σ' s := by
    have h2 := split_eq h
    rw [not_not.1 (mt l_ne.1 hQ')] at h2
    have := (l_nonneg {0, 1, 4}).lt_of_ne (l_ne.2 hQ).symm
    exact l_ne.1 (by linarith [l_nonneg (σ := σ) (s := s) {2, 3}])
  exact switch h ![0, 1, 3, 2, 4] ![0, 4, 3, 2, 1] (by decide) (triple_nice hQ) (R := fun P => Lam P {2, 3} ∧ P ≠ {0, 1, 4})
    (fun P hP => ⟨nested hP h1, by rintro rfl; exact hQ' hP⟩) (by decide +kernel) hQ (by decide +kernel)

theorem quad_nice (h3 : ∀ P ∈ tc σ s, #P ≠ 3) (hQ : {2}ᶜ ∈ tc σ s) : ∃ e : Fin 5 → Fin 5, e.Injective ∧ ∀ P ∈ tc σ s, ¬ Bad (pl e P) := by
  by_cases h : {3, 4} ∈ tc σ s
  · exact ⟨![2, 0, 3, 1, 4], by decide, fun P hP => (show ∀ P, #P ≠ 3 → Lam P {2}ᶜ → Lam P {3, 4} → ¬ Bad (pl ![2, 0, 3, 1, 4] P) by decide +kernel)
      P (h3 P hP) (nested hP hQ) (nested hP h)⟩
  · refine ⟨![2, 0, 1, 3, 4], by decide, fun P hP => (show ∀ P, #P ≠ 3 → Lam P {2}ᶜ → P ≠ {3, 4} → ¬ Bad (pl ![2, 0, 1, 3, 4] P) by decide +kernel)
      P (h3 P hP) (nested hP hQ) (by rintro rfl; exact h hP)⟩

theorem stepB (h : σ.unrootedDist s = σ'.unrootedDist s) (h3 : ∀ P ∈ tc σ s, #P ≠ 3) (h3' : ∀ P ∈ tc σ' s, #P ≠ 3) (hQ : {2}ᶜ ∈ tc σ s) :
    {2}ᶜ ∈ tc σ' s ∧ MM σ s = MM σ' s := by
  obtain ⟨e, he, h1⟩ := quad_nice h3 hQ
  have h2 : {2}ᶜ ∈ tc σ' s := by
    by_contra hQ'
    exact switch h ![0, 1, 2, 3, 4] ![0, 3, 2, 1, 4] ⟨he, by decide⟩ h1 (R := fun P => ¬ (#P = 3 ∨ P = {2}ᶜ))
      (fun P hP => not_or.2 ⟨h3' P hP, by rintro rfl; exact hQ' hP⟩) (by decide +kernel) hQ (by decide +kernel)
  obtain ⟨e', he', h4⟩ := quad_nice h3' h2
  exact ⟨h2, (nice h he he' h1 h4).1⟩

theorem quad_or (hQ : {0, 1, 4} ∈ tc σ s) {P : Finset (Fin 5)} (hP : P ∈ tc σ s) (h : #P = 4) : P = {2}ᶜ ∨ P = {3}ᶜ :=
  (show ∀ P : Finset (Fin 5), #P = 4 → Lam P {0, 1, 4} → P = {2}ᶜ ∨ P = {3}ᶜ by decide +kernel) P h (nested hP hQ)

/-- Comparing `01|2|34` with `01|3|24` locates the outgroup when `{0, 1, 4}` is a trace. -/
theorem swap (hQ : {0, 1, 4} ∈ tc σ s) : let D := 90 * (σ.unrootedDist s (U5 2 3) - σ.unrootedDist s (U5 3 2))
    |D| = 5 * (Om σ s 3 univ - Om σ s 4 univ) ∧ ({2}ᶜ ∈ tc σ s ↔ 0 < D) ∧ ({3}ᶜ ∈ tc σ s ↔ D < 0) := by
  intro D
  obtain ⟨w, -, -, -, h2, -, h6⟩ := key σ s (m := 3) (by simp) (by simp)
  have h7 := h6 test5 _ fun P => quad_x 2
  have h8 := h6 test5' _ fun P => quad_x 3
  have h9 : ∑ F, w F * (wt (O5 2 3) c5 F : ℝ) = ∑ F, w F * (wt (O5 3 2) c5 F : ℝ) := by
    refine sum_congr rfl fun F _ => ?_
    by_cases h : w F = 0
    · simp [h]
    have h10 : (∀ C ∈ F, C ∈ F0 _ ∨ C ∈ O5 2 3) ↔ ∀ C ∈ F, C ∈ F0 _ ∨ C ∈ O5 3 2 := by
      refine forall₂_congr fun C hC => or_congr_right' fun h11 => ?_
      obtain ⟨-, P, hP, h12, h13⟩ := (h2 F h).2 C hC h11
      exact (show ∀ C P : Finset (Fin 5), C ⊆ P → #P ≤ 3 → Lam P {0, 1, 4} → (C ∈ O5 2 3 ↔ C ∈ O5 3 2) by decide +kernel) C P h13 h12 (nested hP hQ)
    simp only [wt, h10]
  rw [h9] at h7
  obtain ⟨h4, h5⟩ := Om_lt σ s
  have h1 a (h : {a}ᶜ ∈ tc σ s) : Om σ s 4 univ < Om σ s 3 univ := h4.lt_of_ne fun h' => h5.1 h' _ h (by simp [card_compl])
  have h3 (h : {2}ᶜ ∈ tc σ s) : {3}ᶜ ∉ tc σ s := fun h' => absurd (four_unique h h' (by decide) (by decide)) (by decide)
  push_cast at h7 h8
  have h10 : {2}ᶜ ∈ tc σ s ∨ {3}ᶜ ∈ tc σ s ∨ Om σ s 4 univ = Om σ s 3 univ := by
    by_contra h
    push Not at h
    exact h.2.2 (h5.2 fun P hP h' => (quad_or hQ hP h').elim (fun h' => h.1 (h' ▸ hP)) fun h' => h.2.1 (h' ▸ hP))
  have h11 := h1 2
  have h12 := h1 3
  have h13 := abs_cases D
  have hD : D = 90 * σ.unrootedDist s (U5 2 3) - 90 * σ.unrootedDist s (U5 3 2) := mul_sub ..
  rw [h7, h8] at hD
  clear h7 h8 h6 h9 h2 h1 h5
  grind

theorem stepC (h : σ.unrootedDist s = σ'.unrootedDist s) (hQ : {0, 1, 4} ∈ tc σ s) :
    Om σ s 3 univ = Om σ' s 3 univ ∧ Om σ s 4 univ = Om σ' s 4 univ ∧ ∀ P ∈ tc σ s, #P = 4 → P ∈ tc σ' s := by
  have hQ' := stepA h hQ
  have h2 := (nice h (by decide) (by decide) (triple_nice hQ) (triple_nice hQ')).1
  obtain ⟨h3, h4, h5⟩ := swap hQ
  obtain ⟨h6, h7, h8⟩ := swap hQ'
  rw [h, h6] at h3
  rw [h] at h4 h5
  simp only [MM] at h2
  refine ⟨by linarith, by linarith, fun P hP h => ?_⟩
  rcases quad_or hQ hP h with rfl | rfl
  exacts [h7.2 (h4.1 hP), h8.2 (h5.1 hP)]

/-- Every trace of size `3` can be relabelled to the standard one. -/
theorem std {P : Finset (Fin 5)} (h : #P = 3) : ∃ e : Equiv.Perm (Fin 5), pl e P = {0, 1, 4} ∧ pl e Pᶜ = {2, 3} :=
  let ⟨_, _, _, h⟩ := (show ∀ P : Finset (Fin 5), #P = 3 → ∃ a b c, let e : Equiv.Perm (Fin 5) := .swap 0 a * .swap 1 b * .swap 4 c; pl e P = {0, 1, 4} ∧ pl e Pᶜ = {2, 3} by decide +kernel) P h
  ⟨_, h⟩

theorem pl_inj (e : Equiv.Perm (Fin 5)) {P Q : Finset (Fin 5)} : pl e P = pl e Q ↔ P = Q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  ext x
  simpa using Finset.ext_iff.1 h (e.symm x)

theorem mem_perm (e : Equiv.Perm (Fin 5)) {P : Finset (Fin 5)} : pl e P ∈ tc σ (s ∘ e) ↔ P ∈ tc σ s := by simp [tc_comp, pl_inj]

theorem l_perm (e : Equiv.Perm (Fin 5)) (P : Finset (Fin 5)) : l σ (s ∘ e) (pl e P) = l σ s P := by simp only [l, T_comp, pl_inj]

theorem triples (h : σ.unrootedDist s = σ'.unrootedDist s) {P : Finset (Fin 5)} (hP : #P = 3) :
    (P ∈ tc σ s → P ∈ tc σ' s) ∧ l σ s Pᶜ + l σ s P = l σ' s Pᶜ + l σ' s P := by
  obtain ⟨e, h1, h2⟩ := std hP
  have := unrooted_res e.injective h
  rw [← mem_perm e, ← mem_perm (σ := σ') e, ← l_perm e P, ← l_perm e Pᶜ, ← l_perm e P, ← l_perm e Pᶜ, h1, h2]
  exact ⟨stepA this, split_eq this⟩

/-- The total internal length of the unrooted species tree is determined. -/
theorem total (h : σ.unrootedDist s = σ'.unrootedDist s) : tk σ s 2 + tk σ s 3 = tk σ' s 2 + tk σ' s 3 := by
  have key (σ : SpeciesTree X) : tk σ s 2 + tk σ s 3 = ∑ P, if #P = 3 then l σ s Pᶜ + l σ s P else 0 := by
    rw [tk, tk, T_l, T_l, ← Equiv.sum_comp (compl_involutive.toPerm _), ← sum_add_distrib]
    refine sum_congr rfl fun P _ => ?_
    have : #Pᶜ = 2 ↔ #P = 3 := by have := card_add_card_compl P; rw [Fintype.card_fin] at this; omega
    simp only [Function.Involutive.coe_toPerm, this]
    split_ifs <;> simp
  rw [key, key]
  exact sum_congr rfl fun P _ => ite_congr rfl (fun h1 => (triples h h1).2) fun _ => rfl

theorem Om3 : Om σ s 3 univ = Real.exp (-(tk σ s 2 + tk σ s 3 + 2 * tk σ s 3)) := by
  rw [Om_eq, T_lin ![1, 1, 2] ![fun P => if #P = 2 then 1 else 0, fun P => if #P = 3 then 1 else 0, fun P => if #P = 3 then 1 else 0] (by decide +kernel)]
  simp [Fin.sum_univ_succ, add_assoc]

theorem tk3 (h : σ.unrootedDist s = σ'.unrootedDist s) (h1 : Om σ s 3 univ = Om σ' s 3 univ) : tk σ s 3 = tk σ' s 3 := by
  rw [Om3, Om3, total h] at h1
  linarith [Real.exp_injective h1]

theorem l_tk {P : Finset (Fin 5)} (hP : P ∈ tc σ s) (h : 3 ≤ #P) : l σ s P = tk σ s #P := T_congr fun Q hQ => by
  congr 1
  exact propext ⟨fun h => h ▸ rfl, fun h1 => four_unique hQ hP (by omega) h1⟩

/-- `stepC`, relabelled. -/
theorem Oms (h : σ.unrootedDist s = σ'.unrootedDist s) {P : Finset (Fin 5)} (hP : P ∈ tc σ s) (h1 : #P = 3) :
    Om σ s 3 univ = Om σ' s 3 univ ∧ Om σ s 4 univ = Om σ' s 4 univ ∧ ∀ P ∈ tc σ s, #P = 4 → P ∈ tc σ' s := by
  obtain ⟨e, h2, -⟩ := std h1
  obtain ⟨h4, h5, h6⟩ := stepC (unrooted_res e.injective h) (h2 ▸ (mem_perm e).2 hP)
  rw [Om_perm e.injective, Om_perm e.injective] at h4 h5
  exact ⟨h4, h5, fun Q hQ hQ' => (mem_perm e).1 (h6 _ ((mem_perm e).2 hQ) (card_pl e.injective Q ▸ hQ'))⟩

theorem quad (h : σ.unrootedDist s = σ'.unrootedDist s) (hQ : {2}ᶜ ∈ tc σ s) : l σ s {2}ᶜ = l σ' s {2}ᶜ := by
  have key : Om σ s 3 univ = Om σ' s 3 univ ∧ Om σ s 4 univ = Om σ' s 4 univ ∧ {2}ᶜ ∈ tc σ' s := by
    by_cases h3 : ∀ P ∈ tc σ s, #P ≠ 3
    · have h3' : ∀ P ∈ tc σ' s, #P ≠ 3 := fun P hP h1 => h3 P ((triples h.symm h1).1 hP) h1
      obtain ⟨h4, h5⟩ := stepB h h3 h3' hQ
      have h6 : Om σ s 3 univ = Om σ' s 3 univ := by rw [Om3, Om3, total h, tk_zero.2 h3, tk_zero.2 h3']
      simp only [MM] at h5
      exact ⟨h6, by linarith, h4⟩
    · push Not at h3
      obtain ⟨P, hP, h1⟩ := h3
      obtain ⟨h4, h5, h6⟩ := Oms h hP h1
      exact ⟨h4, h5, h6 _ hQ rfl⟩
  obtain ⟨h1, h2, h3⟩ := key
  rw [Om4, Om4, h1] at h2
  have := Real.exp_injective (mul_left_cancel₀ (by rw [Om3]; positivity) h2)
  rw [l_tk hQ (by decide), l_tk h3 (by decide)]
  exact (by linarith : tk σ s 4 = tk σ' s 4)

theorem five (h : σ.unrootedDist s = σ'.unrootedDist s) {P : Finset (Fin 5)} (hP : 2 ≤ #P) (hP' : #P ≤ 4) : l σ s P = l σ' s P := by
  have o {σ : SpeciesTree X} {s : Fin 5 → X} {P : Finset (Fin 5)} (h : P ∉ tc σ s) : l σ s P = 0 := not_not.1 (mt l_ne.1 h)
  have h3 {P : Finset (Fin 5)} (hP : #P = 3) : l σ s P = l σ' s P := by
    by_cases h1 : P ∈ tc σ s
    · rw [l_tk h1 hP.ge, l_tk ((triples h hP).1 h1) hP.ge, hP, tk3 h (Oms h h1 hP).1]
    · rw [o h1, o (mt (triples h.symm hP).1 h1)]
  rcases (by omega : #P = 2 ∨ #P = 3 ∨ #P = 4) with h1 | h1 | h1
  · have h2 : #Pᶜ = 3 := by rw [card_compl, h1]; rfl
    have := (triples h h2).2
    rw [compl_compl] at this
    linarith [h3 h2]
  · exact h3 h1
  · obtain ⟨a, h2⟩ := (show ∀ P : Finset (Fin 5), #P = 4 → ∃ a : Fin 5, pl (Equiv.swap 2 a) P = {2}ᶜ by decide +kernel) P h1
    have h := unrooted_res (Equiv.swap 2 a).injective h
    rw [← l_perm (.swap 2 a), ← l_perm (σ := σ') (.swap 2 a), h2]
    by_cases h4 : {2}ᶜ ∈ tc σ (s ∘ Equiv.swap 2 a)
    · exact quad h h4
    by_cases h5 : {2}ᶜ ∈ tc σ' (s ∘ Equiv.swap 2 a)
    · exact (quad h.symm h5).symm
    · rw [o h4, o h5]
