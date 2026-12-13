module

public import VaughtConjecture.Knight.FiniteBandReadback
public import VaughtConjecture.Knight.SuccLimitBandArithmetic
public import VaughtConjecture.Knight.NormalForm

@[expose] public section

namespace VaughtConjecture.Knight

open Value ExtOrd

namespace ExtOrd

noncomputable def jump (τ x : ExtOrd) : ExtOrd := if x ≤ τ then x else ⊤

theorem jump_of_le {τ x : ExtOrd} (h : x ≤ τ) : jump τ x = x := if_pos h
theorem jump_of_not_le {τ x : ExtOrd} (h : ¬ x ≤ τ) : jump τ x = ⊤ := if_neg h
private theorem le_jump (τ x : ExtOrd) : x ≤ jump τ x := by unfold jump; split_ifs <;> simp

theorem jump_mono (τ : ExtOrd) : Monotone (jump τ) := fun x y hxy => by
  by_cases hy : y ≤ τ
  · rw [jump_of_le (hxy.trans hy), jump_of_le hy]; exact hxy
  · rw [jump_of_not_le hy]; exact le_top

theorem jump_min (τ x y : ExtOrd) : jump τ (min x y) = min (jump τ x) (jump τ y) :=
  (jump_mono τ).map_min

@[simp] theorem jump_bot (τ : ExtOrd) : jump τ ⊥ = ⊥ := jump_of_le bot_le

open Classical in
noncomputable def ordOrZero (x : ExtOrd) : Ordinal.{0} :=
  if h : ∃ μ : Ordinal.{0}, x = ofOrd μ then h.choose else 0

theorem ordOrZero_bot : ordOrZero ⊥ = 0 :=
  dite_eq_right fun ⟨μ, hμ⟩ => ofOrd_ne_bot μ hμ.symm

theorem ordOrZero_ofOrd (μ : Ordinal.{0}) : ordOrZero (ofOrd μ) = μ := by
  have h : ∃ μ' : Ordinal.{0}, ofOrd μ = ofOrd μ' := ⟨μ, rfl⟩
  rw [ordOrZero, dite_eq_left h]; exact (ofOrd_inj.mp h.choose_spec).symm

end ExtOrd

namespace Value

theorem finitePart_limitPart_add_nat' {μ : Ordinal.{0}} (hμ : limitPart μ = μ) (i : ℕ) :
    finitePart (μ + i) = i := by have := finitePart_limitPart_add_nat μ i; rwa [hμ] at this

theorem limitPart_add_nat_of_limitPart_eq {μ : Ordinal.{0}} (hμ : limitPart μ = μ) (i : ℕ) :
    limitPart (μ + i) = μ := by have := limitPart_limitPart_add_nat μ i; rwa [hμ] at this

theorem add_omega0_le_limitPart_of_lt {μ ν : Ordinal.{0}} (hμ : limitPart μ = μ)
    (h : μ < limitPart ν) : μ + Ordinal.omega0 ≤ limitPart ν := by
  rw [← hμ] at h ⊢; unfold limitPart at h ⊢
  rw [← Ordinal.mul_succ]
  exact mul_le_mul_right (Order.succ_le_of_lt ((mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mp h)) _

theorem visibilityReplace_lt_of_lt {α μ : Ordinal.{0}} (hα : Order.IsSuccLimit α) (hμ : μ < α)
    (k i : ℕ) : visibilityReplace μ k i < α := by
  unfold visibilityReplace ordinalReplace; split_ifs
  · exact ((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 i)).trans_le
      (add_omega0_le_of_lt_isSuccLimit hα ((limitPart_le μ).trans_lt hμ))
  · exact hμ

theorem visibilityReplace_of_not_lt {μ : Ordinal.{0}} {k i : ℕ} (h : ¬ finitePart μ < k) :
    visibilityReplace μ k i = μ := by unfold visibilityReplace ordinalReplace; rw [ite_eq_right h]

theorem visibilityReplace_lt_of_lt_of_limitPart_eq {μ ν : Ordinal.{0}} (hμ : limitPart μ = μ)
    (hν : ν < μ) (k i : ℕ) : visibilityReplace ν k i < μ := by
  unfold visibilityReplace ordinalReplace; split_ifs
  · have h := add_omega0_le_limitPart_of_lt (limitPart_limitPart ν) (by rw [hμ]; exact (limitPart_le ν).trans_lt hν)
    rw [hμ] at h; exact ((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 i)).trans_le h
  · exact hν

private theorem vr_le_add {μ ν : Ordinal.{0}} (hμ : limitPart μ = μ) {K i : ℕ}
    (hν : ν ≤ μ + K) (k : ℕ) (hi : i ≤ K) : visibilityReplace ν k i ≤ μ + K := by
  unfold visibilityReplace ordinalReplace; split_ifs
  · have hlp : limitPart ν ≤ μ := by have := limitPart_mono hν; rwa [limitPart_add_nat_of_limitPart_eq hμ] at this
    exact add_le_add hlp ((Nat.cast_le (α := Ordinal.{0})).mpr hi)
  · exact hν

private theorem le_vr_of_lt {μ ν : Ordinal.{0}} (hμ : limitPart μ = μ) {K k i : ℕ}
    (hν : μ + K < ν) (hk : k ≤ K) : μ + K ≤ visibilityReplace ν k i := by
  unfold visibilityReplace ordinalReplace; split_ifs with h
  · have hle : μ ≤ limitPart ν := by have := limitPart_mono hν.le; rwa [limitPart_add_nat_of_limitPart_eq hμ] at this
    have hlt : μ < limitPart ν := lt_of_le_of_ne hle fun heq => by
      have : (K : Ordinal.{0}) < finitePart ν := (add_lt_add_iff_left μ).mp (by rwa [← decomposition ν, ← heq] at hν)
      have : K < finitePart ν := by exact_mod_cast this
      omega
    exact (add_le_add le_rfl (Ordinal.natCast_lt_omega0 K).le).trans
      ((add_omega0_le_limitPart_of_lt hμ hlt).trans (le_add_of_nonneg_right zero_le))
  · exact hν.le

end Value

open Transform in
theorem TransformsTo.comp_jump {D : Type*} [Finite D] {grade : D → ℕ} {p q : D → ExtOrd}
    (h : TransformsTo grade p q) {α : Ordinal.{0}} (hα : Order.IsSuccLimit α) (K n : ℕ)
    (hK_le_n : K ≤ n) (hn : ∀ d, grade d ≤ n) (hK : ∀ d, K < grade d → q d < ofOrd α) :
    TransformsTo grade p (fun d => jump (ofOrd (α + K)) (q d)) := by
  classical
  have := Fintype.ofFinite D
  obtain ⟨g, σ, hganti, hgself, hσbot, hσmono, hσ5, heq⟩ := h
  set τ : ExtOrd := ofOrd (α + K)
  have hατ : ofOrd α ≤ τ := ofOrd_le_ofOrd.mpr (le_add_of_nonneg_right zero_le)
  have hαlim := limitPart_of_succLimit hα
  have ord_lt {x : ExtOrd} (hx : x < ofOrd α) : ordOrZero x < α := by
    rcases ExtOrd.cases x with rfl | rfl | ⟨μ, rfl⟩
    · rw [ordOrZero_bot]; exact hα.pos
    · exact absurd hx (not_lt.mpr le_top)
    · rw [ordOrZero_ofOrd]; exact ofOrd_lt_ofOrd.mp hx
  let S : Ordinal.{0} :=
    (Finset.univ.sup fun d => if q d < ofOrd α then ordOrZero (q d) else 0) ⊔
      ((Finset.range (n + 1)).sup fun k => if g k < ofOrd α then ordOrZero (g k) else 0)
  have hS : S < α := sup_lt_iff.mpr
    ⟨(Finset.sup_lt_iff hα.pos).mpr fun d _ => by split_ifs with hd; exacts [ord_lt hd, hα.pos],
     (Finset.sup_lt_iff hα.pos).mpr fun k _ => by split_ifs with hk; exacts [ord_lt hk, hα.pos]⟩
  let c : Ordinal.{0} := limitPart S + (max n (finitePart S) : ℕ)
  have hc : c < α := ((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _)).trans_le
    (add_omega0_le_of_lt_isSuccLimit hα ((limitPart_le S).trans_lt hS))
  have hSc : S ≤ c := (decomposition S).symm.trans_le (add_le_add le_rfl ((Nat.cast_le (α := Ordinal.{0})).mpr (le_max_right _ _)))
  have le_c {x : ExtOrd} (hx : x < ofOrd α) (hord : ordOrZero x ≤ S) : x ≤ ofOrd c := by
    rcases ExtOrd.cases x with rfl | rfl | ⟨μ, rfl⟩
    · exact bot_le
    · exact absurd hx (not_lt.mpr le_top)
    · rw [ordOrZero_ofOrd] at hord; exact ofOrd_le_ofOrd.mpr (hord.trans hSc)
  have hqc (d : D) (hd : q d < ofOrd α) : q d ≤ ofOrd c :=
    le_c hd ((by have := Finset.le_sup (f := fun d => if q d < ofOrd α then ordOrZero (q d) else 0) (Finset.mem_univ d)
                 rwa [ite_eq_left hd] at this : ordOrZero (q d) ≤ _).trans le_sup_left)
  have hgc (k : ℕ) (hk : k ≤ n) (hg : g k < ofOrd α) : g k ≤ ofOrd c :=
    le_c hg ((by have := Finset.le_sup (f := fun k => if g k < ofOrd α then ordOrZero (g k) else 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
                 rwa [ite_eq_left hg] at this : ordOrZero (g k) ≤ _).trans le_sup_right)
  let g' (k : ℕ) : ExtOrd := if k ≤ K then jump τ (g k) else if k ≤ n then (if g k < ofOrd α then g k else ofOrd c) else ⊥
  let σ' (x : ExtOrd) : ExtOrd := jump τ (σ x)
  have evr_le_τ {x : ExtOrd} {k i : ℕ} (hx : x ≤ τ) (hi : i ≤ K) : extVisibilityReplace x k i ≤ τ := by
    rcases ExtOrd.cases x with rfl | rfl | ⟨μ, rfl⟩
    · rw [extVisibilityReplace_bot]; exact bot_le
    · exact absurd hx (not_le.mpr (ofOrd_lt_top _))
    · rw [extVisibilityReplace_ofOrd, ofOrd_le_ofOrd]; exact vr_le_add hαlim (ofOrd_le_ofOrd.mp hx) k hi
  have key (a : ExtOrd) (k i : ℕ) (hkK : k ≤ K) (hik : i ≤ k) (hgk : τ < g k)
      (hb : σ (extVisibilityReplace a k i) ≤ τ) : σ a ≤ τ := by
    rcases ExtOrd.cases a with rfl | rfl | ⟨ν, rfl⟩
    · rw [hσbot]; exact bot_le
    · rwa [extVisibilityReplace_top] at hb
    · rw [extVisibilityReplace_ofOrd] at hb
      by_cases hfp : finitePart ν < k
      · rw [visibilityReplace_of_finitePart_lt hfp] at hb
        rcases lt_or_eq_of_le hik with hik' | rfl
        · have h5 := hσ5 (ofOrd (limitPart ν + i)) k (hb.trans hgk.le) (finitePart ν) hfp.le
          rw [extVisibilityReplace_ofOrd, visibilityReplace_of_finitePart_lt (by rw [finitePart_limitPart_add_nat]; exact hik'),
            limitPart_limitPart_add_nat, decomposition] at h5
          rw [h5]; exact evr_le_τ hb (hfp.le.trans hkK)
        · exact (hσmono (ofOrd_le_ofOrd.mpr ((decomposition ν).symm.trans_le
            (add_le_add le_rfl ((Nat.cast_le (α := Ordinal.{0})).mpr hfp.le))))).trans hb
      · rwa [visibilityReplace_of_not_lt hfp] at hb
  refine ⟨g', σ', ?_, ?_, by simp only [σ', hσbot, jump_bot], fun _ _ hxy => jump_mono τ (hσmono hxy), ?_, ?_⟩
  · intro k₁ k₂ hlt; have hg := hganti k₁ k₂ hlt
    change (if k₂ ≤ K then _ else if k₂ ≤ n then _ else _) ≤ if k₁ ≤ K then _ else if k₁ ≤ n then _ else _
    by_cases h2 : k₂ ≤ K
    · rw [ite_eq_left h2, ite_eq_left (hlt.le.trans h2)]; exact jump_mono τ hg
    · rw [ite_eq_right h2]; by_cases h2n : k₂ ≤ n
      · rw [ite_eq_left h2n]
        by_cases h1 : k₁ ≤ K
        · rw [ite_eq_left h1]; split_ifs with hk₂
          · exact hg.trans (le_jump τ _)
          · exact (ofOrd_lt_ofOrd.mpr hc).le.trans ((not_lt.mp hk₂).trans (hg.trans (le_jump τ _)))
        · rw [ite_eq_right h1, ite_eq_left (hlt.le.trans h2n)]; split_ifs with hk₂ hk₁ hk₁
          · exact hg
          · exact hgc k₂ h2n hk₂
          · exact absurd (lt_of_lt_of_le hk₁ ((not_lt.mp hk₂).trans hg)) (lt_irrefl _)
          · exact le_rfl
      · rw [ite_eq_right h2n]; exact bot_le
  · intro k; change (if k ≤ K then _ else if k ≤ n then _ else _) = extVisibilityReplace (if k ≤ K then _ else if k ≤ n then _ else _) k k
    split_ifs with hk hkn hg
    · by_cases hgk : g k ≤ τ
      · rw [jump_of_le hgk]; exact hgself k
      · rw [jump_of_not_le hgk, extVisibilityReplace_top]
    · exact hgself k
    · rw [extVisibilityReplace_ofOrd, (visibilityReplace_self_iff c k).mpr
        (by rw [finitePart_limitPart_add_nat]; exact hkn.trans (le_max_left _ _))]
    · rw [extVisibilityReplace_bot]
  · intro a k hak i hik; simp only [σ'] at hak ⊢
    by_cases hkK : k ≤ K
    · change jump τ (σ a) ≤ if _ then _ else _ at hak; rw [ite_eq_left hkK] at hak
      by_cases hσa : σ a ≤ τ
      · rw [jump_of_le hσa] at hak ⊢
        have hσag : σ a ≤ g k := (le_or_gt (g k) τ).elim (fun h => by rwa [jump_of_le h] at hak) (fun h => hσa.trans h.le)
        rw [hσ5 a k hσag i hik, jump_of_le (evr_le_τ hσa (hik.trans hkK))]
      · rw [jump_of_not_le hσa] at hak ⊢; rw [extVisibilityReplace_top]
        have hgk : τ < g k := by
          by_contra hle; rw [jump_of_le (not_lt.mp hle)] at hak; exact hσa ((le_top.trans hak).trans (not_lt.mp hle))
        by_contra hne
        exact hσa (key a k i hkK hik hgk (by by_contra hgt; exact hne (jump_of_not_le hgt)))
    · change jump τ (σ a) ≤ if _ then _ else if _ then _ else _ at hak; rw [ite_eq_right hkK] at hak
      by_cases hkn : k ≤ n
      · rw [ite_eq_left hkn] at hak
        have hlt : (if g k < ofOrd α then g k else ofOrd c) < ofOrd α := by split_ifs with h; exacts [h, ofOrd_lt_ofOrd.mpr hc]
        have hle : (if g k < ofOrd α then g k else ofOrd c) ≤ g k := by split_ifs with h; exacts [le_rfl, (ofOrd_lt_ofOrd.mpr hc).le.trans (not_lt.mp h)]
        have hσ'lt := hak.trans_lt hlt
        have hσa : σ a ≤ τ := by by_contra h; rw [jump_of_not_le h] at hσ'lt; exact not_lt.mpr le_top hσ'lt
        rw [jump_of_le hσa] at hak hσ'lt ⊢
        rw [hσ5 a k (hak.trans hle) i hik]
        have hlt' : extVisibilityReplace (σ a) k i < ofOrd α := by
          rcases ExtOrd.cases (σ a) with hb | ht | ⟨μ, hμ⟩
          · rw [hb, extVisibilityReplace_bot]; exact bot_lt_ofOrd _
          · exact absurd (ht ▸ hσ'lt) (not_lt.mpr le_top)
          · rw [hμ, extVisibilityReplace_ofOrd, ofOrd_lt_ofOrd]
            exact visibilityReplace_lt_of_lt hα (ofOrd_lt_ofOrd.mp (hμ ▸ hσ'lt)) k i
        rw [jump_of_le (hlt'.le.trans hατ)]
      · rw [ite_eq_right hkn] at hak
        have hσa : σ a = ⊥ := le_bot_iff.mp ((le_jump τ (σ a)).trans hak)
        have h5 := hσ5 a k (hσa.symm ▸ bot_le) i hik
        rw [hσa, extVisibilityReplace_bot] at h5
        rw [hσa, jump_bot, extVisibilityReplace_bot, h5, jump_bot]
  · intro d; have hd := heq d
    change jump τ (q d) = min (jump τ (σ (p d))) (if _ then _ else if _ then _ else _)
    by_cases hk : grade d ≤ K
    · rw [ite_eq_left hk, hd, jump_min]
    · have hqd0 := hK d (not_le.mp hk)
      rw [ite_eq_right hk, ite_eq_left (hn d), jump_of_le (hqd0.le.trans hατ)]
      by_cases hg : g (grade d) < ofOrd α
      · rw [ite_eq_left hg, hd]
        rcases le_total (σ (p d)) (g (grade d)) with hle | hle
        · rw [min_eq_left hle, jump_of_le ((hd.trans (min_eq_left hle) ▸ hqd0).le.trans hατ), min_eq_left hle]
        · rw [min_eq_right hle, min_eq_right (hle.trans (le_jump τ _))]
      · rw [ite_eq_right hg]
        have hle : σ (p d) ≤ g (grade d) := by by_contra h'; exact hg (by rwa [hd, min_eq_right (not_le.mp h').le] at hqd0)
        have hqeq : q d = σ (p d) := hd.trans (min_eq_left hle)
        rw [hqeq, jump_of_le ((hqeq ▸ hqd0).le.trans hατ), min_eq_left (hqeq ▸ hqc d hqd0)]

namespace ExtOrd

noncomputable def bandMap (α lam : Ordinal.{0}) (K : ℕ) : ExtOrd → ExtOrd
  | ⊥ => ⊥
  | some ⊤ => ofOrd (α + K)
  | some (some ν) => if lam + K ≤ ν then ofOrd (α + K) else if lam ≤ ν then ofOrd (α + finitePart ν) else ofOrd α

theorem bandMap_top (α lam : Ordinal.{0}) (K : ℕ) : bandMap α lam K ⊤ = ofOrd (α + K) := rfl

theorem bandMap_ofOrd_of_cap {α lam : Ordinal.{0}} {K : ℕ} {ν : Ordinal.{0}} (h : lam + K ≤ ν) :
    bandMap α lam K (ofOrd ν) = ofOrd (α + K) := by change (if lam + K ≤ ν then _ else _) = _; rw [ite_eq_left h]

theorem bandMap_ofOrd_of_band {α lam : Ordinal.{0}} {K : ℕ} {ν : Ordinal.{0}} (h₁ : lam ≤ ν)
    (h₂ : ν < lam + K) : bandMap α lam K (ofOrd ν) = ofOrd (α + finitePart ν) := by
  change (if lam + K ≤ ν then _ else if lam ≤ ν then _ else _) = _; rw [ite_eq_right (not_le.mpr h₂), ite_eq_left h₁]

theorem le_bandMap_of_ne_bot (α lam : Ordinal.{0}) (K : ℕ) {x : ExtOrd} (hx : x ≠ ⊥) :
    ofOrd α ≤ bandMap α lam K x := by
  rcases ExtOrd.cases x with rfl | rfl | ⟨ν, rfl⟩
  · exact absurd rfl hx
  · exact ofOrd_le_ofOrd.mpr (le_add_of_nonneg_right zero_le)
  · change ofOrd α ≤ if _ then _ else if _ then _ else _
    split_ifs <;> exact ofOrd_le_ofOrd.mpr (by simp)

private theorem lp_eq_of_band {lam ν : Ordinal.{0}} (hlam : limitPart lam = lam) {K : ℕ}
    (h₁ : lam ≤ ν) (h₂ : ν < lam + K) : limitPart ν = lam := by
  have := limitPart_eq_of_le_of_lt (μ := lam) (z := ν) (hlam.symm ▸ h₁) (hlam.symm ▸ h₂)
  rwa [hlam] at this

private theorem bandMap_le {α lam : Ordinal.{0}} (hlam : limitPart lam = lam) (K : ℕ) (x : ExtOrd) :
    bandMap α lam K x ≤ ofOrd (α + K) := by
  rcases ExtOrd.cases x with rfl | rfl | ⟨ν, rfl⟩
  · exact bot_le
  · exact le_rfl
  · change (if _ then _ else if _ then _ else _) ≤ _
    split_ifs with h1 h2
    · exact le_rfl
    · have hlp := lp_eq_of_band hlam h2 (not_le.mp h1)
      have hfp : finitePart ν < K := Nat.cast_lt.mp ((add_lt_add_iff_left lam).mp
        ((hlp ▸ decomposition ν).trans_lt (not_le.mp h1)))
      exact ofOrd_le_ofOrd.mpr (add_le_add le_rfl ((Nat.cast_le (α := Ordinal.{0})).mpr hfp.le))
    · exact ofOrd_le_ofOrd.mpr (le_add_of_nonneg_right zero_le)

theorem bandMap_mono_of_le {α lam : Ordinal.{0}} (hlam : limitPart lam = lam) (K : ℕ)
    {x y : ExtOrd} (hx : ofOrd lam ≤ x) (hxy : x ≤ y) : bandMap α lam K x ≤ bandMap α lam K y := by
  rcases ExtOrd.cases x with rfl | rfl | ⟨ν, rfl⟩
  · exact absurd hx (not_le.mpr (bot_lt_ofOrd _))
  · rw [top_le_iff.mp hxy]
  · rcases ExtOrd.cases y with rfl | rfl | ⟨ν', rfl⟩
    · exact absurd hxy (not_le.mpr (bot_lt_ofOrd _))
    · exact bandMap_le hlam K _
    · have hνν' := ofOrd_le_ofOrd.mp hxy; have hlν := ofOrd_le_ofOrd.mp hx
      by_cases h1 : lam + K ≤ ν
      · rw [bandMap_ofOrd_of_cap h1, bandMap_ofOrd_of_cap (h1.trans hνν')]
      · by_cases h1' : lam + K ≤ ν'
        · rw [bandMap_ofOrd_of_cap h1']; exact bandMap_le hlam K _
        · rw [bandMap_ofOrd_of_band hlν (not_le.mp h1), bandMap_ofOrd_of_band (hlν.trans hνν') (not_le.mp h1'), ofOrd_le_ofOrd]
          exact add_le_add le_rfl ((Nat.cast_le (α := Ordinal.{0})).mpr
            (finitePart_le_of_le ((lp_eq_of_band hlam hlν (not_le.mp h1)).trans
              (lp_eq_of_band hlam (hlν.trans hνν') (not_le.mp h1')).symm) hνν'))

theorem bandMap_extVisibilityReplace {α lam : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    (hlam : limitPart lam = lam) {K k i : ℕ} (hk : k ≤ K) (hi : i ≤ k) {x : ExtOrd} (hx : ofOrd lam ≤ x) :
    bandMap α lam K (extVisibilityReplace x k i) = extVisibilityReplace (bandMap α lam K x) k i := by
  have hfpK : ¬ finitePart (α + K) < k := by rw [finitePart_succLimit_add_nat hα]; exact not_lt.mpr hk
  rcases ExtOrd.cases x with rfl | rfl | ⟨ν, rfl⟩
  · exact absurd hx (not_le.mpr (bot_lt_ofOrd _))
  · rw [extVisibilityReplace_top, bandMap_top, extVisibilityReplace_ofOrd, visibilityReplace_of_not_lt hfpK]
  · have hlν := ofOrd_le_ofOrd.mp hx; rw [extVisibilityReplace_ofOrd]
    by_cases hcap : lam + K ≤ ν
    · rw [bandMap_ofOrd_of_cap hcap, extVisibilityReplace_ofOrd, visibilityReplace_of_not_lt hfpK]
      rcases hcap.lt_or_eq with hlt | rfl
      · exact bandMap_ofOrd_of_cap (le_vr_of_lt hlam hlt hk)
      · rw [visibilityReplace_of_not_lt (by rw [finitePart_limitPart_add_nat' hlam]; exact not_lt.mpr hk)]
        exact bandMap_ofOrd_of_cap le_rfl
    · have hband := not_le.mp hcap; have hlp := lp_eq_of_band hlam hlν hband
      rw [bandMap_ofOrd_of_band hlν hband, extVisibilityReplace_ofOrd]
      by_cases hfp : finitePart ν < k
      · rw [visibilityReplace_of_finitePart_lt hfp, hlp,
          visibilityReplace_of_finitePart_lt (by rw [finitePart_succLimit_add_nat hα]; exact hfp),
          limitPart_succLimit_add_nat hα]
        rcases lt_or_eq_of_le (hi.trans hk) with hiK | rfl
        · rw [bandMap_ofOrd_of_band (le_add_of_nonneg_right zero_le) ((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hiK)),
            finitePart_limitPart_add_nat' hlam]
        · rw [bandMap_ofOrd_of_cap le_rfl]
      · rw [visibilityReplace_of_not_lt hfp, visibilityReplace_of_not_lt (by rw [finitePart_succLimit_add_nat hα]; exact hfp)]
        exact bandMap_ofOrd_of_band hlν hband

end ExtOrd

theorem min_extVisibilityReplace_cap {μ : Ordinal.{0}} (hμ : limitPart μ = μ) {K K' k i : ℕ}
    (hKK' : K ≤ K') (hk : k ≤ K) (hi : i ≤ k) (x : ExtOrd) (hx : x ≠ ⊤) :
    min (extVisibilityReplace x k i) (ofOrd (μ + K')) = extVisibilityReplace (min x (ofOrd (μ + K'))) k i := by
  have hfp : ¬ finitePart (μ + K') < k := by rw [finitePart_limitPart_add_nat' hμ]; exact not_lt.mpr (hk.trans hKK')
  rcases ExtOrd.cases x with rfl | rfl | ⟨ν, rfl⟩
  · simp only [extVisibilityReplace_bot, min_eq_left bot_le]
  · exact absurd rfl hx
  · rw [extVisibilityReplace_ofOrd]
    rcases le_or_gt ν (μ + K') with hle | hlt
    · rw [min_eq_left (ofOrd_le_ofOrd.mpr (vr_le_add hμ hle k ((hi.trans hk).trans hKK'))),
        min_eq_left (ofOrd_le_ofOrd.mpr hle), extVisibilityReplace_ofOrd]
    · rw [min_eq_right (ofOrd_le_ofOrd.mpr (le_vr_of_lt hμ hlt (hk.trans hKK'))),
        min_eq_right (ofOrd_le_ofOrd.mpr hlt.le), extVisibilityReplace_ofOrd, visibilityReplace_of_not_lt hfp]

end VaughtConjecture.Knight
