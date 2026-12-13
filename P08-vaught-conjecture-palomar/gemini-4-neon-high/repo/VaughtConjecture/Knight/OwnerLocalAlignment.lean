/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GradeCutLayerRows
public import VaughtConjecture.Knight.PairedSlotComparison
public import VaughtConjecture.Knight.CapFirstScalar
public import VaughtConjecture.Knight.AlignedCutEncoding

/-! # Owner alignment without a fixed source grid -/

@[expose] public section

namespace VaughtConjecture.Knight.OwnerLocalAlignment
open Transform Value ExtOrd SharpWitnessComposition
noncomputable section

private theorem invisible_preimage {K i : ℕ} {α : ExtOrd → ExtOrd}
    (hα : Witness (gTop K) α) {x : ExtOrd} {u : Ordinal.{0}} (hi : i < K)
    (hx : α x = ofOrd (limitPart u + i)) :
    ∃ v : Ordinal.{0}, x = ofOrd (limitPart v + i) ∧
      ∀ n ≤ K, α (ofOrd (limitPart v + n)) = ofOrd (limitPart u + n) := by
  have hinvis : ¬ SelfVis K (α x) := by
    rw [hx, selfVis_ofOrd_iff, finitePart_limitPart_add_nat]; exact not_le_of_gt hi
  have hxinvis : ¬ SelfVis K x := fun hv => by
    have he := hα.clause5 x K (by rw [gTop_of_le le_rfl]; exact le_top) K le_rfl
    rw [hv] at he; exact hinvis he.symm
  rcases ExtOrd.cases x with rfl | rfl | ⟨v, rfl⟩
  · exact (hxinvis (selfVis_bot K)).elim
  · exact (hxinvis (extVisibilityReplace_top K K)).elim
  have hv : finitePart v < K := not_le.mp fun h => hxinvis (selfVis_ofOrd_iff.mpr h)
  have orbit (n : ℕ) (hn : n ≤ K) :
      α (ofOrd (limitPart v + n)) = ofOrd (limitPart u + n) := by
    have he := hα.clause5 (ofOrd v) K (by rw [gTop_of_le le_rfl]; exact le_top) n hn
    rw [hx, extVisibilityReplace_ofOrd, visibilityReplace, ite_eq_left hv, ordinalReplace,
      extVisibilityReplace_ofOrd, visibilityReplace,
      ite_eq_left (by rw [finitePart_limitPart_add_nat]; exact hi),
      ordinalReplace, limitPart_limitPart_add_nat] at he
    exact he
  have hoff : finitePart v = i := by
    have he := orbit (finitePart v) hv.le
    rw [decomposition, hx, ofOrd_inj] at he
    exact (Nat.cast_inj.mp ((add_right_inj (limitPart u)).mp he)).symm
  exact ⟨v, by rw [← hoff, decomposition], orbit⟩

private theorem floor_bound {K i : ℕ} {β : ExtOrd → ExtOrd}
    (hβ : Witness (gTop K) β) {v : Ordinal.{0}} (hi : i < K)
    {γ : ExtOrd} (hγ : SelfVis K γ) (hb : γ ≤ β (ofOrd (limitPart v + i))) :
    γ ≤ β (ofOrd (limitPart v)) := by
  have he := hβ.clause5 (ofOrd (limitPart v + i)) K
    (by rw [gTop_of_le le_rfl]; exact le_top) 0 (Nat.zero_le _)
  rw [extVisibilityReplace_ofOrd, visibilityReplace,
    ite_eq_left (by rw [finitePart_limitPart_add_nat]; exact hi),
    ordinalReplace, limitPart_limitPart_add_nat, Nat.cast_zero, add_zero] at he
  rw [he, ← evr_eq_self_of_selfVis hγ 0]
  exact evr_mono hb (Nat.zero_le _)

private theorem strip_unique {K : ℕ} {α : ExtOrd → ExtOrd} (hα : Witness (gTop K) α)
    (hK : 0 < K) {u v w : Ordinal.{0}}
    (hv : ∀ n ≤ K, α (ofOrd (limitPart v + n)) = ofOrd (limitPart u + n))
    (hw : ∀ n ≤ K, α (ofOrd (limitPart w + n)) = ofOrd (limitPart u + n)) :
    limitPart v = limitPart w := by
  have no_lt (v w : Ordinal.{0})
      (hv : ∀ n ≤ K, α (ofOrd (limitPart v + n)) = ofOrd (limitPart u + n))
      (hw : ∀ n ≤ K, α (ofOrd (limitPart w + n)) = ofOrd (limitPart u + n)) :
      ¬ limitPart v < limitPart w := fun hlt => by
    have he := hα.mono (ofOrd_le_ofOrd.mpr (limitPart_add_nat_le_of_lt hlt K))
    have hz := hw 0 (Nat.zero_le K)
    simp only [Nat.cast_zero, add_zero] at hz
    rw [hv K le_rfl, hz, ofOrd_le_ofOrd] at he
    have hk : (0 : Ordinal.{0}) < K := Nat.cast_lt.mpr hK
    exact not_lt_of_ge he (by simpa only [add_zero] using add_lt_add_right hk (limitPart u))
  exact le_antisymm (not_lt.mp (no_lt w v hw hv)) (not_lt.mp (no_lt v w hv hw))

private theorem exists_retuning_with_transfer {K i : ℕ} {α β τ : ExtOrd → ExtOrd}
    (hα : Witness (gTop K) α) (hβ : Witness (gTop K) β) (hτ : Witness (gTop K) τ)
    {x γ M : ExtOrd} {u : Ordinal.{0}} (hi : i < K)
    (hx : α x = ofOrd (limitPart u + i))
    (hγ : SelfVis K γ) (hτbound : ∀ z, τ z ≤ γ) (hsat : τ (α x) = γ)
    (hp : γ ≤ β x) (hβbound : ∀ z, β z ≤ M) :
    ∃ (ρ : ExtOrd → ExtOrd) (δ : ExtOrd), Witness (gTop K) ρ ∧
      γ ≤ δ ∧ δ ≤ M ∧ SelfVis K δ ∧ ρ (ofOrd (limitPart u + K)) = δ ∧
      (∀ z n, n < K → α z = ofOrd (limitPart u + n) → ρ (α z) = β z) ∧
      (∀ z, ofOrd (limitPart u + K) ≤ α z → δ ≤ β z) ∧
      (∀ z, Short K z → min (ρ z) γ = min (τ z) γ) := by
  obtain ⟨v, hv, horbit⟩ := invisible_preimage hα hi hx
  have hbf : γ ≤ β (ofOrd (limitPart v)) := floor_bound hβ hi hγ (hv ▸ hp)
  have htf : τ (ofOrd (limitPart u)) = γ := le_antisymm (hτbound _)
    (floor_bound hτ hi hγ (by rw [← hx, hsat]))
  let η := FiniteOrbitEmbedding.ray K (limitPart u) (limitPart v)
  have hη : Witness (gTop K) η :=
    (FiniteOrbitEmbedding.ray_step K (limitPart_idem v)).normalizedWitness
  let κ := (β ∘ η) ∘ trim K
  have hκ : Witness (gTop K) κ := (bounded_comp hη hβ le_rfl).witness
  let ρ := fun z => max (τ z) (κ z)
  let δ := β (ofOrd (limitPart v + K))
  have hδ : γ ≤ δ := hbf.trans (hβ.mono (ofOrd_le_ofOrd.mpr le_self_add))
  have hδvis : SelfVis K δ := by
    have he := hβ.clause5 (ofOrd (limitPart v + K)) K
      (by rw [gTop_of_le le_rfl]; exact le_top) K le_rfl
    have hvv : SelfVis K (ofOrd (limitPart v + K)) := by
      rw [selfVis_ofOrd_iff, finitePart_limitPart_add_nat]
    rw [hvv] at he; exact he.symm
  have hstrip (n : ℕ) (hn : n ≤ K) :
      ρ (ofOrd (limitPart u + n)) = β (ofOrd (limitPart v + n)) := by
    have hshort : Short K (ofOrd (limitPart u + n)) :=
      Or.inr (Or.inr ⟨_, rfl, by rw [finitePart_limitPart_add_nat]; exact hn⟩)
    have he : η (ofOrd (limitPart u + n)) = ofOrd (limitPart v + n) := by
      simp only [η, FiniteOrbitEmbedding.ray_ofOrd, limitPart_limitPart_add_nat,
        lt_self_iff_false, ite_false, ite_true, finitePart_limitPart_add_nat, min_eq_left hn]
    change max _ _ = _
    rw [show κ (ofOrd (limitPart u + n)) = β (η (ofOrd (limitPart u + n))) by
      simp only [κ, Function.comp_apply, trim_of_short hshort], he, max_eq_right]
    exact (hτbound _).trans (hbf.trans (hβ.mono (ofOrd_le_ofOrd.mpr le_self_add)))
  have hcap (z : ExtOrd) (hz : Short K z) : min (ρ z) γ = min (τ z) γ := by
    classical
    change min (max _ _) γ = _
    rw [show κ z = β (η z) by simp only [κ, Function.comp_apply, trim_of_short hz]]
    have hrc : η z = ⊥ ∨ ofOrd (limitPart u) ≤ z ∧ ofOrd (limitPart v) ≤ η z := by
      rcases ExtOrd.cases z with rfl | rfl | ⟨w, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨le_top, ofOrd_le_ofOrd.mpr le_self_add⟩
      · dsimp only [η]; rw [FiniteOrbitEmbedding.ray_ofOrd]
        by_cases hw : limitPart w < limitPart u
        · exact Or.inl (ite_eq_left hw)
        · rw [ite_eq_right hw]
          refine Or.inr ⟨ofOrd_le_ofOrd.mpr ((not_lt.mp hw).trans (limitPart_le w)), ?_⟩
          split_ifs <;> exact ofOrd_le_ofOrd.mpr le_self_add
    rcases hrc with he | ⟨hzu, hzv⟩
    · rw [he, hβ.bot, max_bot_right]
    · have htz : τ z = γ := le_antisymm (hτbound _) (htf ▸ hτ.mono hzu)
      have hbz : γ ≤ β (η z) := hbf.trans (hβ.mono hzv)
      rw [htz, max_eq_right hbz, min_eq_right hbz, min_self]
  refine ⟨ρ, δ, hτ.max hκ, hδ, hβbound _, hδvis, hstrip K le_rfl, ?_, ?_, hcap⟩
  · intro z n hn hz
    obtain ⟨w, hw, hwo⟩ := invisible_preimage hα hn hz
    have hread : z = ofOrd (limitPart v + n) := by
      simpa only [strip_unique hα (Nat.zero_le n |>.trans_lt hn) horbit hwo] using hw
    exact (congrArg ρ hz).trans ((hstrip n hn.le).trans (congrArg β hread).symm)
  · intro z hz
    have hlow : ofOrd (limitPart v + K) ≤ z := by
      by_contra hn
      have hlt := not_le.mp hn
      rcases ExtOrd.cases z with rfl | rfl | ⟨w, rfl⟩
      · exact not_ofOrd_le_bot _ (hα.bot ▸ hz)
      · exact (not_lt_of_ge le_top hlt).elim
      · have hKn : (K : Ordinal.{0}) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        obtain ⟨t, ht, hwt⟩ := (Ordinal.lt_add_iff hKn).mp (ofOrd_lt_ofOrd.mp hlt)
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (ht.trans (Ordinal.natCast_lt_omega0 K))
        have he := hz.trans (hα.mono (ofOrd_le_ofOrd.mpr hwt))
        rw [horbit n (Nat.cast_lt.mp ht).le, ofOrd_le_ofOrd] at he
        exact not_lt_of_ge he (add_lt_add_right ht (limitPart u))
    exact hβ.mono hlow

/-- Construct the lawful encoded owner face and exact owner-capped readback. -/
theorem exists_coded_face {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
    {sem : Semantics D} (c : Cell D) [Fintype (D.below (D.cell c))]
    {s p : D.below (D.cell c) → ExtOrd}
    (hs : RespectsSemanticsBelow sem (D.cell c) s)
    (hp : RespectsSemanticsBelow sem (D.cell c) p)
    (hproper : ∀ e, s e ≠ ⊤) (hshort : ∀ e, Short (D.grade c) (s e))
    (m : ℕ)
    (hbudget : s ⟨c, GradedLe.refl _⟩ ≤ ofOrd (Ordinal.omega0 * (2 * m : ℕ) + D.grade c))
    {τ : ExtOrd → ExtOrd} {γ : ExtOrd}
    (hτ : Witness (gTop (D.grade c)) τ)
    (hγ : SelfVis (D.grade c) γ) (hpos : ⊥ < γ) (hτbound : ∀ z, τ z ≤ γ)
    (hface : ∀ e, τ (s e) = min (p e) γ)
    (hpc : γ < p ⟨c, GradedLe.refl _⟩) :
    ∃ (h : ExtOrd) (ρ : ExtOrd → ExtOrd) (δ : ExtOrd)
        (f : D.below (D.cell c) → ExtOrd),
      (∃ e, extVisibilityReplace (s e) (D.grade c) (D.grade c) = h) ∧
      τ h = γ ∧ ⊥ < h ∧ SelfVis (D.grade c) h ∧
      h < ofOrd (Ordinal.omega0 * (2 * m + 1 : ℕ)) ∧
      Witness (gTop (D.grade c)) ρ ∧ γ ≤ δ ∧ δ ≤ p ⟨c, GradedLe.refl _⟩ ∧
      SelfVis (D.grade c) δ ∧ ρ h = δ ∧
      RespectsSemanticsBelow sem (D.cell c) f ∧
      (∀ e, min (f e) h = min (s e) h) ∧
      f = AlignedCutEncoding.encode s (fun e => min (p e) (p ⟨c, GradedLe.refl _⟩))
        (D.grade c) (2 * m + 1) h δ ∧
      (∀ e, PaddedSourceDecoder.extend
        (RelativePrefixEncoding.inventory (fun e => min (p e) (p ⟨c, GradedLe.refl _⟩)) δ)
        (D.grade c) (2 * m + 1) ρ δ (f e) = min (p e) (p ⟨c, GradedLe.refl _⟩)) ∧
      (∀ e, min (p e) δ = min (ρ (s e)) δ) ∧
      ∀ z, Short (D.grade c) z → min (ρ z) γ = min (τ z) γ := by
  classical
  let j := D.grade c
  let self : D.below (D.cell c) := ⟨c, GradedLe.refl _⟩
  let M := p self
  let ep : ExtOrd → ExtOrd := fun x => extVisibilityReplace x j j
  have hself_sat : τ (s self) = γ := by rw [hface self, min_eq_right hpc.le]
  obtain ⟨d₀, hd₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun d => τ (s d) = γ)
    (fun d => ep (s d)) ⟨self, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hself_sat⟩⟩
  let h := ep (s d₀)
  have hd₀_sat : τ (s d₀) = γ := (Finset.mem_filter.mp hd₀).2
  have hle_sat (d : D.below (D.cell c)) (hd : τ (s d) = γ) : h ≤ ep (s d) :=
    hmin d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  have hvis : SelfVis j h := by
    rcases ExtOrd.cases (s d₀) with hb | ht | ⟨a, ha⟩
    · simp only [h, ep, hb, extVisibilityReplace_bot]; exact selfVis_bot j
    · exact (hproper d₀ ht).elim
    · simp only [h, ep, ha, extVisibilityReplace_ofOrd, selfVis_ofOrd_iff, finitePart_visibilityReplace]
      split_ifs <;> omega
  have hreach : τ h = γ := le_antisymm (hτbound h)
    (hd₀_sat.symm.trans_le (hτ.mono (le_extVisibilityReplace_self (s d₀) j)))
  have hhpos : ⊥ < h := bot_lt_iff_ne_bot.mpr fun hb => hpos.ne (by rw [← hreach, hb, hτ.bot])
  have howner : h ≤ s self :=
    (hle_sat self hself_sat).trans_eq (hs.orderly self).symm
  have hsubcut (d : D.below (D.cell c)) (hd : s d < h) (hsat : τ (s d) = γ) :
      ∃ (u : Ordinal.{0}) (n : ℕ), n < j ∧
        s d = ofOrd (limitPart u + n) ∧ h = ofOrd (limitPart u + j) := by
    have hstrip : ep (s d) = h :=
      le_antisymm ((evr_mono hd.le le_rfl).trans_eq hvis) (hle_sat d hsat)
    have hnv : ¬ SelfVis j (s d) := fun hv => hd.ne (hv.symm.trans hstrip)
    rcases ExtOrd.cases (s d) with hb | ht | ⟨u, hu⟩
    · exact (hnv (hb ▸ selfVis_bot j)).elim
    · exact (hproper d ht).elim
    · have hn : finitePart u < j := not_le.mp fun h' => hnv (hu ▸ selfVis_ofOrd_iff.mpr h')
      exact ⟨u, finitePart u, hn, by simpa only [limitPart_add_finitePart] using hu, by
        rw [← hstrip]; dsimp only [ep]; rw [hu, extVisibilityReplace_of_finitePart_lt hn]⟩
  have halign_ex : ∃ (ρ : ExtOrd → ExtOrd) (δ : ExtOrd),
      Witness (gTop j) ρ ∧ γ ≤ δ ∧ δ ≤ M ∧ SelfVis j δ ∧ ρ h = δ ∧
      (∀ e, min (p e) δ = min (ρ (s e)) δ) ∧
      (∀ e, δ < min (p e) M → h ≤ s e) ∧
      (∀ z, Short j z → min (ρ z) γ = min (τ z) γ) := by
    by_cases halign : ∀ e : D.below (D.cell c), γ < min (p e) M → h ≤ s e
    · exact ⟨τ, γ, hτ, le_rfl, hpc.le, hγ, hreach, fun e => by rw [min_eq_left (hτbound _), hface],
        halign, fun _ _ => rfl⟩
    push Not at halign
    obtain ⟨d, hpd, hsd⟩ := halign
    have hsat : τ (s d) = γ := le_antisymm (hτbound _) (by
      rw [hface d, min_eq_right (lt_of_lt_of_le hpd (min_le_left _ _)).le])
    obtain ⟨u, i, hi, hdi, hendpoint⟩ := hsubcut d hsd hsat
    obtain ⟨α, hα, _, hαread⟩ := exists_bounded_exact_capped_witness
      (grade := fun x : D.below (D.cell c) => D.grade x.1) (p := s) (c := self)
      (fun x => x.2.2) (hs.orderly self).symm (hs.locality self)
    obtain ⟨β, hβ, hβbound, hβread⟩ := exists_bounded_exact_capped_witness
      (grade := fun x : D.below (D.cell c) => D.grade x.1) (p := p) (c := self)
      (fun x => x.2.2) (hp.orderly self).symm (hp.locality self)
    have ha (e : D.below (D.cell c)) (he : s e < h) : α (sem.E c e) = s e :=
      (hαread e).trans (min_eq_left (he.le.trans howner))
    obtain ⟨ρ, δ, hρ, hγδ, hδM, hδvis, hend, hstrip, habove, hcap⟩ :=
      exists_retuning_with_transfer hα hβ hτ hi ((ha d hsd).trans hdi) hγ hτbound
        (by rw [ha d hsd]; exact hsat) (by rw [hβread d]; exact hpd.le) hβbound
    have hρh : ρ h = δ := hendpoint ▸ hend
    have subread (e : D.below (D.cell c)) (he : s e < h) : min (p e) M = ρ (s e) := by
      by_cases hlo : τ (s e) < γ
      · have hpread : p e = τ (s e) := AmbientGradeCharts.eq_of_cap_below
          (by rw [min_eq_left (hτbound _)]; exact (hface e).symm) hlo
        have hρread : ρ (s e) = τ (s e) := AmbientGradeCharts.eq_of_cap_below (hcap _ (hshort e)) hlo
        rw [hpread, hρread, min_eq_left (hlo.le.trans hpc.le)]
      · obtain ⟨w, n, hn, heq, hwe⟩ := hsubcut e he (le_antisymm (hτbound _) (not_lt.mp hlo))
        have hfloor : limitPart w = limitPart u := by
          simpa only [limitPart_limitPart_add_nat] using congrArg limitPart (ofOrd_inj.mp (hwe.symm.trans hendpoint))
        rw [hfloor] at heq
        exact (hβread e).symm.trans ((hstrip (sem.E c e) n hn ((ha e he).trans heq)).symm.trans
          (congrArg ρ (ha e he)))
    refine ⟨ρ, δ, hρ, hγδ, hδM, hδvis, hρh, fun e => ?_, fun e hhigh => ?_, hcap⟩
    · by_cases he : s e < h
      · rw [← show min (min (p e) M) δ = min (p e) δ by rw [min_assoc, min_eq_right hδM], subread e he]
      · have hpe : δ ≤ p e := (habove _ (by rw [hαread e, ← hendpoint]; exact le_min (not_lt.mp he) howner)).trans
          ((hβread e).le.trans (min_le_left _ _))
        rw [min_eq_right hpe, min_eq_right (hρh ▸ hρ.mono (not_lt.mp he))]
    · by_contra hn
      have he := not_le.mp hn
      exact not_lt_of_ge (by rw [subread e he, ← hρh]; exact hρ.mono he.le) hhigh
  obtain ⟨ρ, δ, hρ, hγδ, hδM, hδvis, hρh, hread, halign, hcap⟩ := halign_ex
  let p₀ := fun e => min (p e) M
  let f := AlignedCutEncoding.encode s p₀ j (2 * m + 1) h δ
  have hroom : h < ofOrd (Ordinal.omega0 * (2 * m + 1 : ℕ)) :=
    (howner.trans hbudget).trans_lt (ofOrd_lt_ofOrd.mpr (code_add_lt_mul (Nat.cast_lt.mpr (by omega)) j))
  refine ⟨h, ρ, δ, f, ⟨d₀, rfl⟩, hreach, hhpos, hvis, hroom, hρ, hγδ, hδM, hδvis, hρh,
    AlignedCutEncoding.encode_respects hs (hp.cap (hp.orderly self).symm) (fun e => e.2.2)
      hvis hhpos.ne' hδvis hroom halign,
    AlignedCutEncoding.encode_cap s p₀ hroom halign, rfl, fun e => ?_, hread, hcap⟩
  exact AlignedCutEncoding.decode_encode s p₀ hρ.mono hroom hρh.ge (fun d => by
    change min (ρ (s d)) δ = min (min (p d) M) δ
    rw [min_assoc, min_eq_right hδM]; exact (hread d).symm) e

end
end VaughtConjecture.Knight.OwnerLocalAlignment
