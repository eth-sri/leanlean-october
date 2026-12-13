module

public import VaughtConjecture.Knight.RestrictedComposition
public import VaughtConjecture.Knight.ProvisionalUniqueness
public import VaughtConjecture.Knight.FiniteRowReadback
public import VaughtConjecture.Knight.Reduction

@[expose] public section

namespace VaughtConjecture.Knight

open TypeTower Value ExtOrd Transform

private theorem limitPart_eq_and_fp_lt {lam ν : Ordinal.{0}} (hlam : limitPart lam = lam)
    {K : ℕ} (h₁ : lam ≤ ν) (h₂ : ν < lam + K) : limitPart ν = lam ∧ finitePart ν < K := by
  have heq : limitPart ν = lam := ((hlam ▸ limitPart_mono h₁).lt_or_eq.resolve_left fun hlt =>
    not_lt.mpr (((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 K)).le.trans
      (add_omega0_le_limitPart_of_lt hlam hlt)) ((limitPart_le ν).trans_lt h₂)).symm
  exact ⟨heq, Nat.cast_lt.mp ((add_lt_add_iff_left lam).mp ((heq ▸ decomposition ν).trans_lt h₂))⟩

private theorem bandMap_min {α lam : Ordinal.{0}} (hlam : limitPart lam = lam) (K : ℕ) {x y : ExtOrd}
    (hx : ofOrd lam ≤ x) (hy : ofOrd lam ≤ y) :
    bandMap α lam K (min x y) = min (bandMap α lam K x) (bandMap α lam K y) :=
  (le_total x y).elim (fun h => by rw [min_eq_left h, min_eq_left (bandMap_mono_of_le hlam K hx h)])
    (fun h => by rw [min_eq_right h, min_eq_right (bandMap_mono_of_le hlam K hy h)])

private theorem bandMap_of_cap_le {α lam : Ordinal.{0}} {K : ℕ} {x : ExtOrd}
    (hx : ofOrd (lam + K) ≤ x) : bandMap α lam K x = ofOrd (α + K) := by
  rcases ExtOrd.cases x with rfl | rfl | ⟨ν, rfl⟩
  · exact absurd hx (not_le.mpr (bot_lt_ofOrd _))
  · exact bandMap_top α lam K
  · exact bandMap_ofOrd_of_cap (ofOrd_le_ofOrd.mp hx)

private theorem cap_of_bandMap_eq_of_lt {α lam : Ordinal.{0}} (hlam : limitPart lam = lam) (K : ℕ)
    {x y : ExtOrd} (hx : ofOrd lam ≤ x) (hxy : x < y)
    (h : bandMap α lam K x = bandMap α lam K y) : ofOrd (lam + K) ≤ x := by
  rcases ExtOrd.cases x with rfl | rfl | ⟨ν, rfl⟩
  · exact absurd hx (not_le.mpr (bot_lt_ofOrd _))
  · exact absurd hxy (not_lt.mpr le_top)
  · by_contra hcap
    have hν : ν < lam + K := not_le.mp fun h' => hcap (ofOrd_le_ofOrd.mpr h')
    have hlν := ofOrd_le_ofOrd.mp hx
    obtain ⟨hlimν, hfpν⟩ := limitPart_eq_and_fp_lt hlam hlν hν
    rw [bandMap_ofOrd_of_band hlν hν] at h
    rcases ExtOrd.cases y with rfl | rfl | ⟨ρ, rfl⟩
    · exact absurd hxy (not_lt.mpr bot_le)
    · rw [bandMap_top, ofOrd_inj] at h; have := Nat.cast_injective (R := Ordinal.{0}) (add_left_cancel h); omega
    · have hνρ := ofOrd_lt_ofOrd.mp hxy
      by_cases hρ : lam + K ≤ ρ
      · rw [bandMap_ofOrd_of_cap hρ, ofOrd_inj] at h
        have := Nat.cast_injective (R := Ordinal.{0}) (add_left_cancel h); omega
      · obtain ⟨hlimρ, _⟩ := limitPart_eq_and_fp_lt hlam (hlν.trans hνρ.le) (not_le.mp hρ)
        rw [bandMap_ofOrd_of_band (hlν.trans hνρ.le) (not_le.mp hρ), ofOrd_inj] at h
        have hfp := Nat.cast_injective (R := Ordinal.{0}) (add_left_cancel h)
        exact lt_irrefl _ (by rwa [← decomposition ν, ← decomposition ρ, hlimν, hlimρ, hfp] at hνρ)

private theorem cap_le_of_witness {g₁ : ℕ → ExtOrd} {σ₁ : ExtOrd → ExtOrd} (hσ₁mono : Monotone σ₁)
    (hσ₁5 : ∀ (a : ExtOrd) (k : ℕ), σ₁ a ≤ g₁ k → ∀ i : ℕ, i ≤ k →
      σ₁ (extVisibilityReplace a k i) = extVisibilityReplace (σ₁ a) k i)
    {lam : Ordinal.{0}} (hlam : limitPart lam = lam) {K k i : ℕ} (hk : k ≤ K)
    {a : ExtOrd} (hcap : ofOrd (lam + K) ≤ g₁ k) (hlt : g₁ k < σ₁ a) :
    ofOrd (lam + K) ≤ σ₁ (extVisibilityReplace a k i) := by
  have hcapa := hcap.trans hlt.le
  rcases ExtOrd.cases a with rfl | rfl | ⟨ν, rfl⟩
  · rwa [extVisibilityReplace_bot]
  · rwa [extVisibilityReplace_top]
  · rw [extVisibilityReplace_ofOrd]
    by_cases hfp : finitePart ν < k
    · have hrep : visibilityReplace ν k i = limitPart ν + i := by
        unfold visibilityReplace ordinalReplace; rw [ite_eq_left hfp]
      by_cases hi' : finitePart ν ≤ i
      · exact hcapa.trans (hσ₁mono (ofOrd_le_ofOrd.mpr (by
          rw [hrep]; exact (decomposition ν).symm.trans_le (add_le_add le_rfl ((Nat.cast_le (α := Ordinal.{0})).mpr hi')))))
      · by_contra hcon
        have h5 := hσ₁5 _ k ((not_le.mp hcon).le.trans hcap) (finitePart ν) hfp.le
        have hback : visibilityReplace (visibilityReplace ν k i) k (finitePart ν) = ν := by
          rw [hrep]; unfold visibilityReplace ordinalReplace
          rw [ite_eq_left (by rw [finitePart_limitPart_add_nat]; exact (not_le.mp hi').trans hfp),
            limitPart_limitPart_add_nat, decomposition]
        rw [extVisibilityReplace_ofOrd, hback] at h5; rw [h5] at hlt
        rcases ExtOrd.cases (σ₁ (ofOrd (visibilityReplace ν k i))) with hb' | ht' | ⟨ρ, hρ⟩
        · rw [hb', extVisibilityReplace_bot] at hlt; exact absurd (hcap.trans_lt hlt) (not_lt.mpr bot_le)
        · exact hcon (ht'.symm ▸ le_top)
        · rw [hρ] at hlt hcon; rw [extVisibilityReplace_ofOrd] at hlt
          have hρ' := ofOrd_lt_ofOrd.mp (not_le.mp hcon)
          have hvr : visibilityReplace ρ k (finitePart ν) ≤ lam + K := by
            unfold visibilityReplace ordinalReplace; split_ifs
            · have hlim : limitPart ρ ≤ lam := by
                by_contra hlt'
                exact not_lt.mpr (((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 K)).le.trans
                  (add_omega0_le_limitPart_of_lt hlam (not_le.mp hlt'))) ((limitPart_le ρ).trans_lt hρ')
              exact add_le_add hlim (Nat.cast_le.mpr (hfp.le.trans hk))
            · exact hρ'.le
          exact absurd (hcap.trans_lt hlt) (not_lt.mpr (ofOrd_le_ofOrd.mpr hvr))
    · rw [visibilityReplace_of_not_lt hfp]; exact hcapa

private theorem merge_bandMap {D : Type*} [Finite D] {grade : D → ℕ} {p q r q' : D → ExtOrd}
    (g : ℕ → ExtOrd) (σ : ExtOrd → ExtOrd) (hσbot : σ ⊥ = ⊥) (hσmono : Monotone σ)
    (hσ5 : ∀ (a : ExtOrd) (k : ℕ), σ a ≤ g k → ∀ i : ℕ, i ≤ k →
      σ (extVisibilityReplace a k i) = extVisibilityReplace (σ a) k i)
    (heq : ∀ d, q d = min (σ (p d)) (g (grade d)))
    (g₁ : ℕ → ExtOrd) (σ₁ : ExtOrd → ExtOrd)
    (hg₁anti : ∀ n m : ℕ, n < m → g₁ m ≤ g₁ n) (hg₁self : ∀ n : ℕ, g₁ n = extVisibilityReplace (g₁ n) n n)
    (hσ₁mono : Monotone σ₁)
    (hσ₁5 : ∀ (a : ExtOrd) (k : ℕ), σ₁ a ≤ g₁ k → ∀ i : ℕ, i ≤ k →
      σ₁ (extVisibilityReplace a k i) = extVisibilityReplace (σ₁ a) k i)
    (heq₁ : ∀ d, r d = min (σ₁ (p d)) (g₁ (grade d)))
    {α lam : Ordinal.{0}} (hα : Order.IsSuccLimit α) (hlam : limitPart lam = lam) (K J : ℕ)
    (hJK : J ≤ K) (hgr : ∀ d, grade d ≤ J) (hgJ : ∀ k, k ≤ J → g k = ⊤)
    (hbound : ∀ d, q d < ofOrd α ∨ q d = ⊤) (hlow : ∀ d, q d < ofOrd α → q' d = q d)
    (htop : ∀ d, q d = ⊤ → ofOrd lam ≤ r d ∧ q' d = bandMap α lam K (r d)) :
    TransformsTo grade p q' := by
  classical
  have := Fintype.ofFinite D
  have hlam_ne_bot {x : ExtOrd} (hx : ofOrd lam ≤ x) : x ≠ ⊥ := fun hb =>
    not_le.mpr (bot_lt_ofOrd lam) (hb ▸ hx)
  have hq (d : D) : q d = σ (p d) := by rw [heq d, hgJ _ (hgr d), min_top_right]
  let S : Ordinal.{0} := Finset.univ.sup fun d => if σ (p d) < ofOrd α then ordOrZero (σ (p d)) else 0
  have hS : S < α := (Finset.sup_lt_iff hα.pos).mpr fun d _ => by
    split_ifs with hd
    · rcases ExtOrd.cases (σ (p d)) with hb | ht | ⟨ν, hν⟩
      · rw [hb, ordOrZero_bot]; exact hα.pos
      · exact absurd (ht ▸ hd) (not_lt.mpr le_top)
      · rw [hν, ordOrZero_ofOrd]; exact ofOrd_lt_ofOrd.mp (hν ▸ hd)
    · exact hα.pos
  let μ := limitPart S; have hμ := limitPart_limitPart S
  let K' := max K (finitePart S); have hKK' : K ≤ K' := le_max_left _ _
  let c₁ : Ordinal.{0} := μ + K'; let c : Ordinal.{0} := μ + (K' + 1 : ℕ)
  have hμα := add_omega0_le_of_lt_isSuccLimit hα ((limitPart_le S).trans_lt hS)
  have hc₁α : ofOrd c₁ < ofOrd α := ofOrd_lt_ofOrd.mpr (((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _)).trans_le hμα)
  have hcα : ofOrd c < ofOrd α := ofOrd_lt_ofOrd.mpr (((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _)).trans_le hμα)
  have hc₁c' : ofOrd c₁ < ofOrd c := ofOrd_lt_ofOrd.mpr ((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self _)))
  have hσc (d : D) (hd : σ (p d) < ofOrd α) : σ (p d) ≤ ofOrd c₁ := by
    have hxS : ordOrZero (σ (p d)) ≤ S := by
      have := Finset.le_sup (f := fun d => if σ (p d) < ofOrd α then ordOrZero (σ (p d)) else 0) (Finset.mem_univ d)
      rwa [ite_eq_left hd] at this
    rcases ExtOrd.cases (σ (p d)) with hb | ht | ⟨ν, hν⟩
    · exact hb.symm ▸ bot_le
    · exact absurd (ht ▸ hd) (not_lt.mpr le_top)
    · rw [hν, ordOrZero_ofOrd] at hxS; rw [hν, ofOrd_le_ofOrd]
      exact hxS.trans ((decomposition S).symm.trans_le (add_le_add le_rfl ((Nat.cast_le (α := Ordinal.{0})).mpr (le_max_right _ _))))
  let σ' (a : ExtOrd) : ExtOrd :=
    if σ a < ofOrd α then min (σ a) (ofOrd c₁) else if σ₁ a < ofOrd lam then ofOrd c else bandMap α lam K (σ₁ a)
  let g' (k : ℕ) : ExtOrd := if k ≤ J then (if ofOrd lam ≤ g₁ k then bandMap α lam K (g₁ k) else ofOrd c₁) else ⊥
  have hσ'high_ge {a} (ha : ¬ σ a < ofOrd α) : ofOrd c ≤ σ' a := by
    change ofOrd c ≤ if _ then _ else if _ then _ else _
    rw [ite_eq_right ha]; split_ifs with hl
    · exact le_rfl
    · exact hcα.le.trans (le_bandMap_of_ne_bot α lam K (hlam_ne_bot (not_lt.mp hl)))
  have hg'ge {k} (hk : k ≤ J) : ofOrd c₁ ≤ g' k := by
    change ofOrd c₁ ≤ if _ then (if _ then _ else _) else _
    rw [ite_eq_left hk]; split_ifs with hl
    · exact hc₁α.le.trans (le_bandMap_of_ne_bot α lam K (hlam_ne_bot hl))
    · exact le_rfl
  refine ⟨g', σ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ hlt
    change (if k₂ ≤ J then _ else _) ≤ _
    split_ifs with h2 hl2
    · have h1 := hlt.le.trans h2
      have hl1 := hl2.trans (hg₁anti _ _ hlt)
      change _ ≤ if _ then (if _ then _ else _) else _
      rw [ite_eq_left h1, ite_eq_left hl1]; exact bandMap_mono_of_le hlam K hl2 (hg₁anti _ _ hlt)
    · exact hg'ge (hlt.le.trans h2)
    · exact bot_le
  · intro k; change (if k ≤ J then _ else _) = extVisibilityReplace (if k ≤ J then _ else _) k k
    split_ifs with hk hl
    · have h1 := bandMap_extVisibilityReplace (α := α) hα hlam (hk.trans hJK) le_rfl hl
      rwa [← hg₁self k] at h1
    · rw [extVisibilityReplace_ofOrd, (visibilityReplace_self_iff c₁ k).mpr
        (by rw [finitePart_limitPart_add_nat' hμ K']; exact (hk.trans hJK).trans hKK')]
    · rw [extVisibilityReplace_bot]
  · change (if _ then _ else _) = ⊥; rw [ite_eq_left (by rw [hσbot]; exact bot_lt_ofOrd _), hσbot, min_eq_left bot_le]
  · intro a b hab; change (if _ then _ else _) ≤ if _ then _ else _
    by_cases ha : σ a < ofOrd α
    · rw [ite_eq_left ha]
      by_cases hb : σ b < ofOrd α
      · rw [ite_eq_left hb]; exact min_le_min_right _ (hσmono hab)
      · exact (min_le_right _ _).trans (hc₁c'.le.trans (hσ'high_ge hb))
    · have hb : ¬ σ b < ofOrd α := fun hb => ha ((hσmono hab).trans_lt hb)
      rw [ite_eq_right ha, ite_eq_right hb]
      by_cases hla : σ₁ a < ofOrd lam
      · rw [ite_eq_left hla]; split_ifs with hlb
        · exact le_rfl
        · exact hcα.le.trans (le_bandMap_of_ne_bot α lam K (hlam_ne_bot (not_lt.mp hlb)))
      · have hlb : ¬ σ₁ b < ofOrd lam := fun hlb => hla ((hσ₁mono hab).trans_lt hlb)
        rw [ite_eq_right hla, ite_eq_right hlb]; exact bandMap_mono_of_le hlam K (not_lt.mp hla) (hσ₁mono hab)
  · intro a k hak i hik
    by_cases hk : k ≤ J
    · have hkK := hk.trans hJK
      have h5 := hσ5 a k (by rw [hgJ k hk]; exact le_top) i hik
      by_cases ha : σ a < ofOrd α
      · have hlt : σ (extVisibilityReplace a k i) < ofOrd α := by
          rw [h5]; rcases ExtOrd.cases (σ a) with hb | ht | ⟨ν, hν⟩
          · rw [hb, extVisibilityReplace_bot]; exact bot_lt_ofOrd _
          · exact absurd (ht ▸ ha) (not_lt.mpr le_top)
          · rw [hν, extVisibilityReplace_ofOrd, ofOrd_lt_ofOrd]
            exact visibilityReplace_lt_of_lt hα (ofOrd_lt_ofOrd.mp (hν ▸ ha)) k i
        change (if _ then _ else _) = extVisibilityReplace (if _ then _ else _) k i
        rw [ite_eq_left hlt, ite_eq_left ha, h5]
        exact min_extVisibilityReplace_cap hμ hKK' hkK hik (σ a) ha.ne_top
      · have hhi : ¬ σ (extVisibilityReplace a k i) < ofOrd α := by
          rw [h5]; rcases ExtOrd.cases (σ a) with hb | ht | ⟨ν, hν⟩
          · exact absurd (bot_lt_ofOrd α) (hb ▸ ha)
          · rw [ht, extVisibilityReplace_top]; exact not_lt.mpr le_top
          · rw [hν, extVisibilityReplace_ofOrd]; intro hlt
            have hαν : α ≤ ν := not_lt.mp fun h => ha (hν.symm ▸ ofOrd_lt_ofOrd.mpr h)
            have hlt' := ofOrd_lt_ofOrd.mp hlt; unfold visibilityReplace ordinalReplace at hlt'
            split_ifs at hlt'
            · exact not_le.mpr hlt' ((succLimit_le_limitPart hα hαν).trans (le_add_of_nonneg_right zero_le))
            · exact not_le.mpr hlt' hαν
        have hgk : ofOrd lam ≤ g₁ k := by
          by_contra hl; change σ' a ≤ if _ then (if _ then _ else _) else _ at hak
          rw [ite_eq_left hk, ite_eq_right hl] at hak
          exact lt_irrefl _ (hc₁c'.trans_le ((hσ'high_ge ha).trans hak))
        by_cases hla : σ₁ a < ofOrd lam
        · have h5₁ := hσ₁5 a k (hla.le.trans hgk) i hik
          have hla' : σ₁ (extVisibilityReplace a k i) < ofOrd lam := by
            rw [h5₁]; rcases ExtOrd.cases (σ₁ a) with hb | ht | ⟨ν, hν⟩
            · rw [hb, extVisibilityReplace_bot]; exact bot_lt_ofOrd _
            · exact absurd (ht ▸ hla) (not_lt.mpr le_top)
            · rw [hν, extVisibilityReplace_ofOrd, ofOrd_lt_ofOrd]
              exact visibilityReplace_lt_of_lt_of_limitPart_eq hlam (ofOrd_lt_ofOrd.mp (hν ▸ hla)) k i
          change (if _ then _ else if _ then _ else _) = extVisibilityReplace (if _ then _ else if _ then _ else _) k i
          rw [ite_eq_right hhi, ite_eq_left hla', ite_eq_right ha, ite_eq_left hla, extVisibilityReplace_ofOrd,
            visibilityReplace_of_not_lt (by rw [finitePart_limitPart_add_nat' hμ (K' + 1)]; omega)]
        · change (if _ then _ else if _ then _ else _) ≤ if _ then (if _ then _ else _) else _ at hak
          rw [ite_eq_right ha, ite_eq_right hla, ite_eq_left hk, ite_eq_left hgk] at hak
          have hla₀ := not_lt.mp hla
          rcases le_or_gt (σ₁ a) (g₁ k) with hle | hlt
          · have h5₁ := hσ₁5 a k hle i hik
            have hla' : ¬ σ₁ (extVisibilityReplace a k i) < ofOrd lam := by
              rw [h5₁]; rcases ExtOrd.cases (σ₁ a) with hb | ht | ⟨ν, hν⟩
              · exact absurd (hb ▸ hla₀) (not_le.mpr (bot_lt_ofOrd _))
              · rw [ht, extVisibilityReplace_top]; exact not_lt.mpr le_top
              · rw [hν, extVisibilityReplace_ofOrd]; apply not_lt.mpr; rw [ofOrd_le_ofOrd]
                unfold visibilityReplace ordinalReplace; split_ifs
                · exact (hlam ▸ limitPart_mono (ofOrd_le_ofOrd.mp (hν ▸ hla₀))).trans (le_add_of_nonneg_right zero_le)
                · exact ofOrd_le_ofOrd.mp (hν ▸ hla₀)
            change (if _ then _ else if _ then _ else _) = extVisibilityReplace (if _ then _ else if _ then _ else _) k i
            rw [ite_eq_right hhi, ite_eq_right hla', ite_eq_right ha, ite_eq_right hla, h5₁]
            exact bandMap_extVisibilityReplace hα hlam hkK hik hla₀
          · have hcap := cap_of_bandMap_eq_of_lt hlam K hgk hlt
              (le_antisymm (bandMap_mono_of_le hlam K hgk hlt.le) hak)
            have hcapa' := cap_le_of_witness hσ₁mono hσ₁5 hlam hkK hcap hlt (i := i)
            have hla' : ¬ σ₁ (extVisibilityReplace a k i) < ofOrd lam :=
              not_lt.mpr ((ofOrd_le_ofOrd.mpr (le_add_of_nonneg_right zero_le)).trans hcapa')
            change (if _ then _ else if _ then _ else _) = extVisibilityReplace (if _ then _ else if _ then _ else _) k i
            rw [ite_eq_right hhi, ite_eq_right hla', ite_eq_right ha, ite_eq_right hla,
              bandMap_of_cap_le hcapa', bandMap_of_cap_le (hcap.trans hlt.le), extVisibilityReplace_ofOrd,
              visibilityReplace_of_not_lt (by
                rw [finitePart_limitPart_add_nat' (le_antisymm (limitPart_le α) (succLimit_le_limitPart hα le_rfl))]
                exact not_lt.mpr hkK)]
    · change σ' a ≤ if _ then _ else _ at hak; rw [ite_eq_right hk] at hak
      have hσ'a := le_bot_iff.mp hak
      have ha : σ a < ofOrd α := by
        by_contra h; exact not_le.mpr (bot_lt_ofOrd c) (hσ'a ▸ hσ'high_ge h)
      have hσab : σ a = ⊥ := by
        change (if _ then _ else _) = ⊥ at hσ'a; rw [ite_eq_left ha] at hσ'a
        by_contra hne; exact lt_irrefl _ (hσ'a ▸ lt_min (bot_lt_iff_ne_bot.mpr hne) (bot_lt_ofOrd c₁))
      have h5 := hσ5 a k (hσab.symm ▸ bot_le) i hik
      rw [hσab, extVisibilityReplace_bot] at h5
      change (if _ then _ else _) = extVisibilityReplace (if _ then _ else _) k i
      rw [ite_eq_left (by rw [h5]; exact bot_lt_ofOrd _), h5, min_eq_left bot_le,
        ite_eq_left ha, hσab, min_eq_left bot_le, extVisibilityReplace_bot]
  · intro d; rcases hbound d with hd | hd
    · have hσ : σ (p d) < ofOrd α := hq d ▸ hd
      change q' d = min (if _ then _ else _) _
      rw [hlow d hd, hq d, ite_eq_left hσ, min_eq_left (hσc d hσ), min_eq_left ((hσc d hσ).trans (hg'ge (hgr d)))]
    · obtain ⟨hlr, hq'⟩ := htop d hd
      have hσ : ¬ σ (p d) < ofOrd α := by rw [← hq d, hd]; exact not_lt.mpr le_top
      rw [heq₁ d] at hlr
      have hl₁ := hlr.trans (min_le_left _ _); have hl₂ := hlr.trans (min_le_right _ _)
      change q' d = min (if _ then _ else if _ then _ else _) (if _ then (if _ then _ else _) else _)
      rw [hq', heq₁ d, ite_eq_right hσ, ite_eq_right (not_lt.mpr hl₁), ite_eq_left (hgr d), ite_eq_left hl₂,
        bandMap_min hlam K hl₁ hl₂]

namespace StageType

variable {α : Ordinal.{0}} {n : ℕ}

private theorem band_trichotomy (x y : Ordinal.{0}) (K : ℕ) :
    limitPart x = limitPart y ∨ limitPart x + K ≤ y ∨ limitPart y + K ≤ x := by
  have go {a b : Ordinal.{0}} (h : limitPart a < limitPart b) : limitPart a + K ≤ b :=
    (add_le_add le_rfl (Ordinal.natCast_lt_omega0 K).le).trans
      ((add_omega0_le_limitPart_of_lt (limitPart_limitPart a) h).trans (limitPart_le b))
  rcases lt_trichotomy (limitPart x) (limitPart y) with h | h | h
  · exact Or.inr (Or.inl (go h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (go h))

private theorem limitPart_eq_of_not_cap {p : S α n} {Θ : Cell p.scheme.scheme}
    (hsc : p.scheme.scheme.scope Θ = Finset.univ) (hgr : p.scheme.scheme.grade Θ = p.topGrade)
    (hΘ : p.label Θ = ⊤) {d d' : p.scheme.scheme.below (p.scheme.scheme.cell Θ)}
    (hd : p.label d.1 = ⊤) (hd' : p.label d'.1 = ⊤)
    (hcap : ¬ p.ProvisionalCap d.1) (hcap' : ¬ p.ProvisionalCap d'.1)
    {ν ν' : Ordinal.{0}} (hν : p.scheme.rows.E Θ d = ofOrd ν) (hν' : p.scheme.rows.E Θ d' = ofOrd ν') :
    finitePart ν < p.topGrade ∧ finitePart ν' < p.topGrade ∧ limitPart ν = limitPart ν' := by
  have hfp {e : p.scheme.scheme.below (p.scheme.scheme.cell Θ)} {μ : Ordinal.{0}}
      (he : p.label e.1 = ⊤) (hce : ¬ p.ProvisionalCap e.1) (hμ : p.scheme.rows.E Θ e = ofOrd μ) :
      finitePart μ < p.topGrade := by
    by_contra hge
    exact hce ⟨Θ, e.2, e, hsc, hgr, hΘ, he, by
      change extVisibilityReplace (p.scheme.rows.E Θ e) _ _ ≤ p.scheme.rows.E Θ e
      rw [hμ, extVisibilityReplace_ofOrd, (visibilityReplace_self_iff μ _).mpr (not_lt.mp hge)]⟩
  have h1 := hfp hd hcap hν; have h2 := hfp hd' hcap' hν'
  refine ⟨h1, h2, ?_⟩
  rcases band_trichotomy ν ν' p.topGrade with h | h | h
  · exact h
  · exact (hcap' ⟨Θ, d'.2, d, hsc, hgr, hΘ, hd, by
      change extVisibilityReplace (p.scheme.rows.E Θ d) _ _ ≤ p.scheme.rows.E Θ d'
      rw [hν, hν', extVisibilityReplace_ofOrd, visibilityReplace_of_finitePart_lt h1, ofOrd_le_ofOrd]; exact h⟩).elim
  · exact (hcap ⟨Θ, d.2, d', hsc, hgr, hΘ, hd', by
      change extVisibilityReplace (p.scheme.rows.E Θ d') _ _ ≤ p.scheme.rows.E Θ d
      rw [hν, hν', extVisibilityReplace_ofOrd, visibilityReplace_of_finitePart_lt h2, ofOrd_le_ofOrd]; exact h⟩).elim

theorem ProvisionalCap.transport {p : S α n} {d : Cell p.scheme.scheme} (hcap : p.ProvisionalCap d)
    {Θ : Cell p.scheme.scheme} (hdΘ : GradedLe (p.scheme.scheme.cell d) (p.scheme.scheme.cell Θ))
    (hsc : p.scheme.scheme.scope Θ = Finset.univ) (hgr : p.scheme.scheme.grade Θ = p.topGrade) :
    ∃ Sg : p.scheme.scheme.below (p.scheme.scheme.cell Θ), p.label Sg.1 = ⊤ ∧
      extVisibilityReplace (p.scheme.rows.E Θ Sg) p.topGrade p.topGrade ≤ p.scheme.rows.E Θ ⟨d, hdΘ⟩ := by
  obtain ⟨Θ', hdΘ', Sg', _, hgr', hΘ', hSg', hle⟩ := hcap
  set K := p.topGrade
  have hΘ'Θ : GradedLe (p.scheme.scheme.cell Θ') (p.scheme.scheme.cell Θ) :=
    ⟨by change p.scheme.scheme.scope Θ' ⊆ p.scheme.scheme.scope Θ; rw [hsc]; exact Finset.subset_univ _,
     (hgr'.trans hgr.symm).le⟩
  by_contra hnc; push Not at hnc
  set a := p.scheme.rows.E Θ ⟨d, hdΘ⟩
  set Y := p.scheme.rows.E Θ ⟨Θ', hΘ'Θ⟩
  set s := p.scheme.rows.E Θ ⟨Sg'.1, Sg'.2.trans hΘ'Θ⟩
  set b := p.scheme.rows.E Θ' ⟨d, hdΘ'⟩
  set t := p.scheme.rows.E Θ' Sg'
  have hYself : extVisibilityReplace Y K K = Y := by
    have := p.scheme.rows.orderly Θ ⟨Θ', hΘ'Θ⟩
    change Y = extVisibilityReplace Y (p.scheme.scheme.grade Θ') (p.scheme.scheme.grade Θ') at this
    rw [hgr'] at this; exact this.symm
  have haY : a < Y := hYself ▸ hnc ⟨Θ', hΘ'Θ⟩ hΘ'
  obtain ⟨g', σ', hganti, -, -, hσmono, hσ5, hloc⟩ := (p.scheme.consistent Θ).locality ⟨Θ', hΘ'Θ⟩
  have hYg : Y ≤ g' K := by
    have h0 := hloc ⟨Θ', GradedLe.refl _⟩; change min Y Y = min _ (g' (p.scheme.scheme.grade Θ')) at h0
    rw [min_self, hgr'] at h0; exact h0.le.trans (min_le_right _ _)
  have hg_le {c : p.scheme.scheme.below (p.scheme.scheme.cell Θ')} : g' K ≤ g' (p.scheme.scheme.grade c.1) :=
    (c.2.2.trans_eq hgr').lt_or_eq.elim (hganti _ _) fun h => h ▸ le_rfl
  have eq_of_lt {c : p.scheme.scheme.below (p.scheme.scheme.cell Θ')}
      (hlt : p.scheme.rows.E Θ ⟨c.1, c.2.trans hΘ'Θ⟩ < Y) :
      p.scheme.rows.E Θ ⟨c.1, c.2.trans hΘ'Θ⟩ = σ' (p.scheme.rows.E Θ' c) := by
    have h0 := hloc c; change min (p.scheme.rows.E Θ ⟨c.1, c.2.trans hΘ'Θ⟩) Y = _ at h0
    rw [min_eq_left hlt.le] at h0
    exact (le_total (σ' (p.scheme.rows.E Θ' c)) (g' (p.scheme.scheme.grade c.1))).elim
      (fun h => by rwa [min_eq_left h] at h0)
      (fun h => absurd (hlt.trans_le (hYg.trans hg_le)) (not_lt.mpr (by rw [min_eq_right h] at h0; exact h0.ge)))
  have htb : σ' (extVisibilityReplace t K K) ≤ a := by
    have haσ : a = σ' b := eq_of_lt (c := ⟨d, hdΘ'⟩) haY; rw [haσ]; exact hσmono hle
  rcases lt_or_ge s Y with hsY | hsY
  · have hsσ := eq_of_lt (c := Sg') hsY
    rw [hσ5 t K (hsσ ▸ hsY.le.trans hYg) K le_rfl, ← hsσ] at htb
    exact not_le.mpr (hnc ⟨Sg'.1, Sg'.2.trans hΘ'Θ⟩ hSg') htb
  · have h0 := hloc Sg'; change min s Y = min (σ' t) _ at h0; rw [min_eq_right hsY] at h0
    exact not_lt.mpr ((h0.le.trans (min_le_left _ _)).trans ((hσmono (le_extVisibilityReplace_self t K)).trans htb)) haY

private theorem exists_bandBridge (p : S α n) {Θ : Cell p.scheme.scheme}
    (hsc : p.scheme.scheme.scope Θ = Finset.univ) (hgr : p.scheme.scheme.grade Θ = p.topGrade)
    (hΘ : p.label Θ = ⊤) :
    ∃ lam : Ordinal.{0}, limitPart lam = lam ∧
      ∀ d : p.scheme.scheme.below (p.scheme.scheme.cell Θ), p.label d.1 = ⊤ →
        ofOrd lam ≤ p.scheme.rows.E Θ d ∧
          p.IsProvisionalValue d.1 (bandMap α lam p.topGrade (p.scheme.rows.E Θ d)) := by
  classical
  set K := p.topGrade
  let CapAt (d : p.scheme.scheme.below (p.scheme.scheme.cell Θ)) : Prop :=
    ∃ Sg : p.scheme.scheme.below (p.scheme.scheme.cell Θ), p.label Sg.1 = ⊤ ∧
      extVisibilityReplace (p.scheme.rows.E Θ Sg) K K ≤ p.scheme.rows.E Θ d
  have hcapval {d : p.scheme.scheme.below (p.scheme.scheme.cell Θ)} (hd : p.label d.1 = ⊤) (hc : p.ProvisionalCap d.1) :
      p.IsProvisionalValue d.1 (ofOrd (α + K)) := Or.inr (Or.inl ⟨hd, hc, rfl⟩)
  have hrow {d : p.scheme.scheme.below (p.scheme.scheme.cell Θ)} (hd : p.label d.1 = ⊤) :
      p.scheme.rows.E Θ d = ⊤ ∨ ∃ ν, p.scheme.rows.E Θ d = ofOrd ν := by
    rcases ExtOrd.cases (p.scheme.rows.E Θ d) with hb | ht | ⟨ν, hν⟩
    · exact absurd hb (row_ne_bot_of_label_top p hΘ d hd)
    · exact Or.inl ht
    · exact Or.inr ⟨ν, hν⟩
  have htopcap {d : p.scheme.scheme.below (p.scheme.scheme.cell Θ)} (hd : p.label d.1 = ⊤) (ht : p.scheme.rows.E Θ d = ⊤) :
      p.ProvisionalCap d.1 := ⟨Θ, d.2, d, hsc, hgr, hΘ, hd, by
        change extVisibilityReplace (p.scheme.rows.E Θ d) _ _ ≤ p.scheme.rows.E Θ d; rw [ht]; exact le_top⟩
  by_cases hex : ∃ (d₀ : p.scheme.scheme.below (p.scheme.scheme.cell Θ)) (ν₀ : Ordinal.{0}),
      p.label d₀.1 = ⊤ ∧ ¬ p.ProvisionalCap d₀.1 ∧ p.scheme.rows.E Θ d₀ = ofOrd ν₀
  · obtain ⟨d₀, ν₀, hd₀, hc₀, hν₀⟩ := hex
    have hcapge : ∀ (ν : Ordinal.{0}) (d : p.scheme.scheme.below (p.scheme.scheme.cell Θ)),
        p.label d.1 = ⊤ → p.scheme.rows.E Θ d = ofOrd ν → CapAt d → limitPart ν₀ + K ≤ ν := by
      intro ν; induction ν using WellFoundedLT.induction with
      | _ ν ih =>
      intro d hd hν ⟨Sg, hSg, hle⟩
      rw [hν] at hle
      rcases hrow hSg with ht | ⟨μ, hμ⟩
      · exact absurd (ht ▸ hle) (not_le.mpr (ofOrd_lt_top _))
      · rw [hμ, extVisibilityReplace_ofOrd, ofOrd_le_ofOrd] at hle
        by_cases hcapS : CapAt Sg
        · rcases lt_or_ge μ ν with hlt | hge
          · exact (ih μ hlt Sg hSg hμ hcapS).trans ((le_visibilityReplace_self μ K).trans hle)
          · have hfpμ : K ≤ finitePart μ := by
              by_contra hlt; rw [visibilityReplace_of_finitePart_lt (not_le.mp hlt)] at hle
              exact not_le.mpr (hge.trans_lt (by conv_lhs => rw [← decomposition μ]
                                                 exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (not_le.mp hlt)))) hle
            rw [(visibilityReplace_self_iff μ K).mpr hfpμ] at hle
            obtain rfl : μ = ν := le_antisymm hle hge
            have hlp : limitPart ν₀ ≤ limitPart μ := by
              by_contra hlt
              exact hc₀ ⟨Θ, d₀.2, Sg, hsc, hgr, hΘ, hSg, by
                change extVisibilityReplace (p.scheme.rows.E Θ Sg) _ _ ≤ p.scheme.rows.E Θ d₀
                rw [hμ, hν₀, extVisibilityReplace_ofOrd, (visibilityReplace_self_iff μ K).mpr hfpμ, ofOrd_le_ofOrd]
                exact (((decomposition μ).symm.trans_lt
                  ((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _))).trans_le
                  ((add_omega0_le_limitPart_of_lt (limitPart_limitPart μ) (not_le.mp hlt)).trans (limitPart_le ν₀))).le⟩
            exact (add_le_add hlp (Nat.cast_le.mpr hfpμ)).trans_eq (decomposition μ)
        · have hncS : ¬ p.ProvisionalCap Sg.1 := fun hc => hcapS (hc.transport Sg.2 hsc hgr)
          obtain ⟨hfpμ, -, hlp⟩ := limitPart_eq_of_not_cap hsc hgr hΘ hSg hd₀ hncS hc₀ hμ hν₀
          rwa [visibilityReplace_of_finitePart_lt hfpμ, hlp] at hle
    refine ⟨limitPart ν₀, limitPart_limitPart ν₀, fun d hd => ?_⟩
    rcases hrow hd with ht | ⟨ν, hν⟩
    · rw [ht, bandMap_top]; exact ⟨le_top, hcapval hd (htopcap hd ht)⟩
    · rw [hν]; by_cases hc : p.ProvisionalCap d.1
      · have hge := hcapge ν d hd hν (hc.transport d.2 hsc hgr)
        exact ⟨ofOrd_le_ofOrd.mpr ((le_add_of_nonneg_right zero_le).trans hge),
          by rw [bandMap_ofOrd_of_cap hge]; exact hcapval hd hc⟩
      · obtain ⟨hfp, -, hlp⟩ := limitPart_eq_of_not_cap hsc hgr hΘ hd hd₀ hc hc₀ hν hν₀
        have hlν : limitPart ν₀ ≤ ν := hlp ▸ limitPart_le ν
        have hlt : ν < limitPart ν₀ + K := hlp ▸ (by conv_lhs => rw [← decomposition ν]
                                                     exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hfp))
        refine ⟨ofOrd_le_ofOrd.mpr hlν, by
          rw [bandMap_ofOrd_of_band hlν hlt]
          exact Or.inr (Or.inr ⟨hd, hc, finitePart ν, ⟨Θ, d.2, hsc, hgr, hΘ, by
            change p.scheme.rows.E Θ d = extVisibilityReplace (p.scheme.rows.E Θ d) _ _
            rw [hν, extVisibilityReplace_ofOrd, visibilityReplace_of_finitePart_lt hfp, decomposition]⟩, rfl⟩)⟩
  · push Not at hex
    refine ⟨0, by simp [limitPart], fun d hd => ?_⟩
    have hc : p.ProvisionalCap d.1 :=
      (hrow hd).elim (htopcap hd) fun ⟨ν, hν⟩ => by_contra fun hnc => hex d ν hd hnc hν
    rcases hrow hd with ht | ⟨ν, hν⟩
    · rw [ht, bandMap_top]; exact ⟨le_top, hcapval hd hc⟩
    · rw [hν]
      obtain ⟨Sg₁, h1, h2⟩ := hc.transport d.2 hsc hgr
      have hK : (0 : Ordinal.{0}) + K ≤ ν := by
        rw [zero_add]
        rcases hrow h1 with ht | ⟨μ, hμ⟩
        · exact absurd (hν ▸ ht ▸ h2) (not_le.mpr (ofOrd_lt_top _))
        · change extVisibilityReplace (p.scheme.rows.E Θ Sg₁) _ _ ≤ p.scheme.rows.E Θ d at h2
          rw [hμ, hν, extVisibilityReplace_ofOrd, ofOrd_le_ofOrd] at h2
          refine le_trans ?_ h2; unfold visibilityReplace ordinalReplace; split_ifs with hfp
          · exact le_add_of_nonneg_left zero_le
          · exact (Nat.cast_le.mpr (not_lt.mp hfp)).trans ((le_add_of_nonneg_left zero_le).trans_eq (decomposition μ))
      exact ⟨ofOrd_le_ofOrd.mpr zero_le, by rw [bandMap_ofOrd_of_cap hK]; exact hcapval hd hc⟩

theorem le_someProvisionalValue_of_top {p : S α n} {Xi : Cell p.scheme.scheme}
    (htop : p.label Xi = ⊤) : ofOrd α ≤ p.someProvisionalValue Xi := by
  by_cases hcap : p.ProvisionalCap Xi
  · rw [someProvisionalValue_of_cap htop hcap]; exact ofOrd_le_ofOrd.mpr (le_add_of_nonneg_right zero_le)
  · obtain ⟨i, -, -, hval⟩ := someProvisionalValue_of_band htop hcap
    rw [hval]; exact ofOrd_le_ofOrd.mpr (le_add_of_nonneg_right zero_le)

theorem someProvisionalValue_lt_add_omega (p : S α n) (Xi : Cell p.scheme.scheme) :
    p.someProvisionalValue Xi < ofOrd (α + Ordinal.omega0) :=
  (p.someProvisionalValue_le Xi).trans_lt (ofOrd_lt_ofOrd.mpr ((add_lt_add_iff_left α).mpr (Ordinal.natCast_lt_omega0 _)))

theorem truncExt_someProvisionalValue (p : S α n) (Xi : Cell p.scheme.scheme) :
    truncExt α (p.someProvisionalValue Xi) = p.label Xi := by
  by_cases htop : p.label Xi = ⊤
  · rw [htop]; by_cases hcap : p.ProvisionalCap Xi
    · rw [someProvisionalValue_of_cap htop hcap]; exact truncExt_ofOrd_of_le (le_add_of_nonneg_right zero_le)
    · obtain ⟨_, -, -, hval⟩ := someProvisionalValue_of_band htop hcap
      rw [hval]; exact truncExt_ofOrd_of_le (le_add_of_nonneg_right zero_le)
  · rw [someProvisionalValue_of_ne_top htop]
    exact truncExt_id_of_lt ((p.label_bound Xi).resolve_right htop)

private theorem locality_of_top (p : S α n) {Θ : Cell p.scheme.scheme} (hΘ : p.label Θ = ⊤) :
    ∃ (g : ℕ → ExtOrd) (σ : ExtOrd → ExtOrd),
      σ ⊥ = ⊥ ∧ Monotone σ ∧
      (∀ (a : ExtOrd) (k : ℕ), σ a ≤ g k → ∀ i : ℕ, i ≤ k →
        σ (extVisibilityReplace a k i) = extVisibilityReplace (σ a) k i) ∧
      (∀ d : p.scheme.scheme.below (p.scheme.scheme.cell Θ),
        p.label d.1 = min (σ (p.scheme.rows.E Θ d)) (g (p.scheme.scheme.grade d.1))) ∧
      (∀ k, k ≤ p.scheme.scheme.grade Θ → g k = ⊤) := by
  obtain ⟨g, σ, hganti, _, hσbot, hσmono, hσ5, heq⟩ := p.respects.locality Θ
  have heq' (d : p.scheme.scheme.below (p.scheme.scheme.cell Θ)) :
      p.label d.1 = min (σ (p.scheme.rows.E Θ d)) (g (p.scheme.scheme.grade d.1)) := by
    have := heq d; change min (p.label d.1) (p.label Θ) = _ at this; rwa [hΘ, min_top_right] at this
  refine ⟨g, σ, hσbot, hσmono, hσ5, heq', fun k hk => ?_⟩
  have hgtop : g (p.scheme.scheme.grade Θ) = ⊤ :=
    top_le_iff.mp ((hΘ.symm.trans (heq' ⟨Θ, GradedLe.refl _⟩)).le.trans (min_le_right _ _))
  exact hk.lt_or_eq.elim (fun hlt => top_le_iff.mp (hgtop ▸ hganti _ _ hlt)) fun h => h ▸ hgtop

theorem provisionalLift_respects (p : S α n) (hα : Order.IsSuccLimit α) :
    RespectsSemantics p.scheme.rows p.someProvisionalValue where
  orderly Xi := by
    by_cases htop : p.label Xi = ⊤
    · by_cases hcap : p.ProvisionalCap Xi
      · rw [someProvisionalValue_of_cap htop hcap, extVisibilityReplace_ofOrd]
        exact congrArg ofOrd ((visibilityReplace_self_iff _ _).mpr
          (by rw [finitePart_succLimit_add_nat hα]; exact grade_le_topGrade_of_top htop)).symm
      · obtain ⟨i, ⟨Θ, hXi, hsc, hgr, hΘ, heq⟩, -, hval⟩ := someProvisionalValue_of_band htop hcap
        obtain ⟨β, hβ, _, hi⟩ := ProvisionalBand.exists_ordinal htop hcap hXi hsc hgr hΘ heq
        have hord := p.scheme.rows.orderly Θ ⟨Xi, hXi⟩
        rw [hβ, extVisibilityReplace_ofOrd, ofOrd_inj] at hord
        rw [hval, extVisibilityReplace_ofOrd]
        exact congrArg ofOrd ((visibilityReplace_self_iff _ _).mpr
          (by rw [finitePart_succLimit_add_nat hα, hi]; exact (visibilityReplace_self_iff β _).mp hord.symm)).symm
    · rw [someProvisionalValue_of_ne_top htop]; exact p.respects.orderly Xi
  locality Sig := by
    by_cases htop : p.label Sig = ⊤
    · obtain ⟨Θ, hSgΘ, hsc, hgr, hΘ⟩ := exists_top_witness htop
      obtain ⟨g, σ, hσbot, hσmono, hσ5, heq', hgJ⟩ := locality_of_top p htop
      obtain ⟨g₁, σ₁, hg₁anti, hg₁self, _, hσ₁mono, hσ₁5, heq₁⟩ := (p.scheme.consistent Θ).locality ⟨Sig, hSgΘ⟩
      obtain ⟨lam, hlam, hbridge⟩ := exists_bandBridge p hsc hgr hΘ
      obtain ⟨hlSg, hvalSg⟩ := hbridge ⟨Sig, hSgΘ⟩ htop
      have hpSg := (isProvisionalValue_iff.mp hvalSg).symm
      have hpSgα : ofOrd α ≤ p.someProvisionalValue Sig :=
        hpSg.symm ▸ le_bandMap_of_ne_bot α lam p.topGrade fun hb => not_le.mpr (bot_lt_ofOrd _) (hb ▸ hlSg)
      refine merge_bandMap (q := fun d => p.label d.1)
        (r := fun d => min (p.scheme.rows.E Θ (CellScheme.below.incl ⟨Sig, hSgΘ⟩ d)) (p.scheme.rows.E Θ ⟨Sig, hSgΘ⟩))
        g σ hσbot hσmono hσ5 heq' g₁ σ₁ hg₁anti hg₁self hσ₁mono hσ₁5 heq₁ hα hlam
        p.topGrade (p.scheme.scheme.grade Sig) (grade_le_topGrade_of_top htop) (fun d => d.2.2) hgJ
        (fun d => p.label_bound d.1)
        (fun d hd => by rw [someProvisionalValue_of_ne_top hd.ne_top]; exact min_eq_left (hd.le.trans hpSgα))
        (fun d hd => by
          obtain ⟨hle, hval⟩ := hbridge (CellScheme.below.incl ⟨Sig, hSgΘ⟩ d) hd
          have hpd : p.someProvisionalValue d.1 = bandMap α lam p.topGrade (p.scheme.rows.E Θ (CellScheme.below.incl ⟨Sig, hSgΘ⟩ d)) :=
            (isProvisionalValue_iff.mp hval).symm
          exact ⟨le_min hle hlSg, by rw [hpd, hpSg, bandMap_min hlam p.topGrade hle hlSg]⟩)
    · have hlt := (p.label_bound Sig).resolve_right htop
      have hfun : (fun d : p.scheme.scheme.below (p.scheme.scheme.cell Sig) =>
          min (p.someProvisionalValue d.1) (p.someProvisionalValue Sig)) = fun d => min (p.label d.1) (p.label Sig) := by
        funext d; rw [someProvisionalValue_of_ne_top htop]
        by_cases hd : p.label d.1 = ⊤
        · rw [hd, min_top_left, min_eq_right (hlt.le.trans (le_someProvisionalValue_of_top hd))]
        · rw [someProvisionalValue_of_ne_top hd]
      rw [hfun]; exact p.respects.locality Sig
  availability Sig Xi₀ hsub hgrade := by
    by_cases htop : p.label Sig = ⊤
    · obtain ⟨Θ, hSgΘ, hsc, hgr, hΘ⟩ := exists_top_witness htop
      have hXi₀Θ : GradedLe (p.scheme.scheme.cell Xi₀) (p.scheme.scheme.cell Θ) :=
        ⟨by change p.scheme.scheme.scope Xi₀ ⊆ p.scheme.scheme.scope Θ; rw [hsc]; exact Finset.subset_univ _,
         by change p.scheme.scheme.grade Xi₀ ≤ p.scheme.scheme.grade Θ; rw [← hgrade]; exact hSgΘ.2⟩
      obtain ⟨Xi, hcell, hle⟩ := (p.scheme.consistent Θ).availability ⟨Sig, hSgΘ⟩ ⟨Xi₀, hXi₀Θ⟩ hsub hgrade
      obtain ⟨g, σ, _, hσmono, _, heq', hgJ⟩ := locality_of_top p hΘ
      have hlabel (d : p.scheme.scheme.below (p.scheme.scheme.cell Θ)) : p.label d.1 = σ (p.scheme.rows.E Θ d) := by
        rw [heq' d, hgJ (p.scheme.scheme.grade d.1) d.2.2, min_top_right]
      have hXitop : p.label Xi.1 = ⊤ :=
        top_le_iff.mp ((htop.symm.trans (hlabel ⟨Sig, hSgΘ⟩)).le.trans ((hσmono hle).trans (hlabel Xi).symm.le))
      obtain ⟨lam, hlam, hbridge⟩ := exists_bandBridge p hsc hgr hΘ
      obtain ⟨hlSg, hvalSg⟩ := hbridge ⟨Sig, hSgΘ⟩ htop
      obtain ⟨_, hvalXi⟩ := hbridge Xi hXitop
      exact ⟨Xi.1, hcell, by
        rw [← isProvisionalValue_iff.mp hvalSg, ← isProvisionalValue_iff.mp hvalXi]
        exact bandMap_mono_of_le hlam p.topGrade hlSg hle⟩
    · obtain ⟨Xi, hcell, hle⟩ := p.respects.availability Sig Xi₀ hsub hgrade
      refine ⟨Xi, hcell, ?_⟩; rw [someProvisionalValue_of_ne_top htop]
      by_cases hXi : p.label Xi = ⊤
      · exact ((p.label_bound Sig).resolve_right htop).le.trans (le_someProvisionalValue_of_top hXi)
      · rwa [someProvisionalValue_of_ne_top hXi]

noncomputable def provisionalLift (p : S α n) (hα : Order.IsSuccLimit α) : S (α + Ordinal.omega0) n where
  scheme := p.scheme
  label := p.someProvisionalValue
  label_bound Xi := Or.inl (p.someProvisionalValue_lt_add_omega Xi)
  respects := provisionalLift_respects p hα

end StageType
end VaughtConjecture.Knight
