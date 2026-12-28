module

public import Erdos821.S2.CycleFibers
public import Erdos821.S2.PerformedSigns

/-! The exact distinct-birth inclusion-exclusion expansion by equality rank. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

lemma birthMobius_eq_sign_mul_factorials {a : ℕ} (π : Finset (Finset (Fin a))) :
    birthMobius π = (-1) ^ birthRank π *
      ∏ B ∈ π, ((B.card - 1).factorial : ℤ) := by
  simp only [birthMobius, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, birthRank]

/-- Distinctness is an exact sum over disjoint nonsingleton blocks.
Unperformed addresses contribute no block conditions. -/
theorem distinct_birth_expansion (a) (performed : Finset (Fin a)) (value) :
    (if Set.InjOn value performed then (1 : ℤ) else 0) =
      ∑ π ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        if birthEvent performed value π then birthMobius π else 0 := by
  let C : Finset (Finset (Finset (Fin a))) :=
    Finset.univ.powerset.powerset.filter BirthCollection
  let term (σ : Equiv.Perm (Fin a)) : ℤ :=
    if σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
      then Equiv.Perm.sign σ else 0
  have hterm (π : Finset (Finset (Fin a))) (σ : Equiv.Perm (Fin a))
      (hσ : σ ∈ permutationsWithBlocks π) :
      term σ = if birthEvent performed value π then (Equiv.Perm.sign σ : ℤ) else 0 := by
    have he := show birthEvent performed value (cycleBirthBlocks σ) ↔ σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i by
        classical
        constructor
        · intro h
          constructor
          · intro i hi
            obtain ⟨c, hc, hi⟩ :=
              Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hi
            exact (h c.support (Finset.mem_image.mpr ⟨c, hc, rfl⟩)).1 hi
          · intro i
            by_cases hi : σ i = i
            · grind
            · obtain ⟨c, hc, hic⟩ :=
                Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
                  (Equiv.Perm.mem_support.mpr hi)
              rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 i hic]
              exact (h c.support (Finset.mem_image.mpr ⟨c, hc, rfl⟩)).2
                (c i) (Equiv.Perm.apply_mem_support.mpr hic) i hic
        · rintro ⟨hs, hv⟩ B hB
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
          constructor
          · exact (Equiv.Perm.mem_cycleFactorsFinset_support_le hc).trans hs
          · intro i hi j hj
            have hp : ∀ n : ℕ, ∀ x, value ((c ^ n) x) = value x := by
              intro n
              induction n with
              | zero => simp
              | succ n ih =>
                intro x
                rw [pow_succ, Equiv.Perm.mul_apply, ih, show ∀ x, value _ = value x by
                    intro x
                    by_cases hx : x ∈ c.support
                    · rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx]
                      exact hv x
                    · rw [Equiv.Perm.notMem_support.mp hx]]
            obtain ⟨n, hn⟩ :=
              ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.sameCycle
                (Equiv.Perm.mem_support.mp hi) (Equiv.Perm.mem_support.mp hj)).exists_nat_pow_eq
            grind
    rw [(Finset.mem_filter.mp hσ).2] at he
    grind
  have hfiber (π : Finset (Finset (Fin a))) (hπ : π ∈ C) :
      ∑ σ ∈ Finset.univ.filter (fun σ => cycleBirthBlocks σ = π), term σ =
        if birthEvent performed value π then birthMobius π else 0 := by
    calc
      _ = _ :=
        Finset.sum_congr rfl (hterm π)
      _ = _ := by
        by_cases he : birthEvent performed value π
        · simp only [ite_eq_left he]
          have hs (σ : Equiv.Perm (Fin a)) (hσ : σ ∈ permutationsWithBlocks π) :
              (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ birthRank π := by
            rw [cycleBirthBlocks_sign, (Finset.mem_filter.mp hσ).2]
          calc
            _ = ∑ σ ∈ permutationsWithBlocks π, (-1 : ℤ) ^ birthRank π :=
              Finset.sum_congr rfl hs
            _ = (permutationsWithBlocks π).card * (-1 : ℤ) ^ birthRank π := by simp
            _ = birthMobius π := by
              rw [permutationsWithBlocks_card π (show BirthCollection π by grind), birthMobius_eq_sign_mul_factorials]
              simp only [Nat.cast_prod]
              ring
        · simp only [ite_eq_right he, Finset.sum_const_zero]
  calc
    _ = _ := by
      refine (show (if Set.InjOn value performed then (1 : ℤ) else 0) = ∑ σ : Equiv.Perm (Fin a), if σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i then (Equiv.Perm.sign σ : ℤ) else 0 by
          classical
          let M : Matrix (Fin a) (Fin a) ℤ := fun r c =>
            if c ∈ performed then if r ∈ performed ∧ value r = value c then 1 else 0
            else if r = c then 1 else 0
          let cond (σ : Equiv.Perm (Fin a)) (i : (Fin a)) : Prop :=
            if i ∈ performed then σ i ∈ performed ∧ value (σ i) = value i else σ i = i
          have hcond (σ : Equiv.Perm (Fin a)) : (∀ i, cond σ i) ↔
              σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i := by
            constructor
            · intro h
              constructor
              · intro i hi
                by_contra hn
                exact Equiv.Perm.mem_support.mp hi (by grind)
              grind
            · rintro ⟨hs, hv⟩ i
              by_cases hi : i ∈ performed
              · have ho : σ i ∈ performed := by
                  by_cases hfix : σ i = i
                  · grind
                  · exact hs (Equiv.Perm.apply_mem_support.mpr (Equiv.Perm.mem_support.mpr hfix))
                grind
              · have hfix : σ i = i := Equiv.Perm.notMem_support.mp (fun h => hi (hs h))
                grind
          have hentry (σ : Equiv.Perm (Fin a)) (i : (Fin a)) :
              M (σ i) i = if cond σ i then (1 : ℤ) else 0 := by
            grind
          have hprod (σ : Equiv.Perm (Fin a)) :
              ∏ i, M (σ i) i =
                if σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i then (1 : ℤ) else 0 := by
            by_cases he : σ.support ⊆ performed ∧ ∀ i, value (σ i) = value i
            · have hc := (hcond σ).mpr he
              rw [ite_eq_left he]
              apply Finset.prod_eq_one
              grind
            · obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, cond σ i by grind)
              rw [ite_eq_right he]
              apply Finset.prod_eq_zero (Finset.mem_univ i)
              grind

          calc
            _ = M.det := by
                by_cases hv : Set.InjOn value performed
                · simp [hv, show M = 1 by
                      ext r c
                      by_cases hc : c ∈ performed
                      · simp only [M, ite_eq_left hc, show r ∈ performed ∧ value r = value c ↔ r = c by
                            constructor
                            · rintro ⟨hr, he⟩
                              exact hv hr hc he
                            grind, Matrix.one_apply]
                      · simp only [M, ite_eq_right hc, Matrix.one_apply]]
                · change ¬ ∀ r ∈ performed, ∀ c ∈ performed, value r = value c → r = c at hv
                  push Not at hv
                  obtain ⟨r, hr, c, hc, he, hrc⟩ := hv
                  simp only [show ¬ Set.InjOn value performed from by
                    intro h; exact hrc (h hr hc he), ↓reduceIte]
                  exact (Matrix.det_zero_of_row_eq hrc (by grind)).symm
            _ = _ := by
              rw [Matrix.det_apply']
              apply Finset.sum_congr rfl
              intro σ _
              rw [hprod]
              simp).trans ?_
      grind
    _ = _ :=
      (Finset.sum_fiberwise_of_maps_to (by
          intro σ _
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_powerset.mpr ?_, cycleBirthBlocks_collection σ⟩
          simp) term).symm
    _ = _ := Finset.sum_congr rfl hfiber
