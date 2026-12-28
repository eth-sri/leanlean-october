module

public import Erdos821.S2.LiveValues
public import Erdos821.P3Live.Conservation

/-! A chronological multiset bound: stores and promotions do not create births. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem sum_fin_through {R } [AddCommMonoid R] (n) (f : Fin n → R) (i : Fin n) :
    (∑ j : Fin n, if j.val ≤ i.val then f j else 0) =
      (∑ j : Fin n, if j.val < i.val then f j else 0) + f i := by
  calc
    _ = ∑ j : Fin n, ((if j.val < i.val then f j else 0) + if j = i then f i else 0) := by
      grind
    _ = _ := by simp [Finset.sum_add_distrib]

theorem finite_multiset_growth (n) (initial)
    (before after ghost : Fin (n + 1) → Multiset ℕ) (fresh : Fin n → Multiset ℕ)
    (hzero : before 0 = initial)
    (hghost : ∀ i, after i ≤ before i + ghost i)
    (hedge : ∀ i : Fin n, before i.succ ≤ after i.castSucc + fresh i) :
    ∀ i, before i ≤ initial + (∑ j, if j.val < i.val then ghost j else 0) +
        (∑ e : Fin n, if e.val < i.val then fresh e else 0) ∧
      after i ≤ initial + (∑ j, if j.val ≤ i.val then ghost j else 0) +
        ∑ e : Fin n, if e.val < i.val then fresh e else 0 := by
  have hG (i : Fin n) : (∑ j : Fin (n + 1), if j.val < i.succ.val then ghost j else 0) =
      ∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then ghost j else 0 := by
    simp
  have hE (i : Fin n) : (∑ e : Fin n, if e.val < i.succ.val then fresh e else 0) =
      (∑ e : Fin n, if e.val < i.castSucc.val then fresh e else 0) + fresh i := by
    simpa  using sum_fin_through n fresh i
  intro i
  induction i using Fin.induction with
  | zero =>
      constructor
      · simp [hzero]
      · rw [sum_fin_through]
        simpa [hzero] using hghost 0
  | succ i ih =>
      have hb : before i.succ ≤ initial + (∑ j : Fin (n + 1), if j.val < i.succ.val then ghost j else 0) +
          ∑ e : Fin n, if e.val < i.succ.val then fresh e else 0 := by
        calc
          _ ≤ _ := hedge i
          _ ≤ _ :=
            add_le_add ih.2 (le_refl _)
          _ = _ := by rw [hG, hE]; ac_rfl
      constructor
      · exact hb
      · calc
          _ ≤ _ := hghost i.succ
          _ ≤ _ :=
            add_le_add hb (le_refl _)
          _ = _ := by rw [sum_fin_through]; ac_rfl

theorem big_live_structure {M : ℕ} (s : P.MemoryState M) (hs : (liveValues s).Nodup) (g : P.BigGroup) :
    Function.Injective (s.2.1 g.val) ∧ (pendingPrimes (s.2.2 g)).Nodup ∧
      Disjoint (activePrimes s.2.1 g.val) (pendingPrimes (s.2.2 g)) := by
  have hg := Multiset.nodup_add.mp (Multiset.Nodup.of_map Subtype.val (Multiset.nodup_of_le (by
        unfold liveValues
        exact Finset.single_le_sum (f := fun h => (groupLivePrimes s h).map Subtype.val)
          (fun _ _ => zero_le) (Finset.mem_univ g)) hs))
  refine ⟨?_, hg.2⟩
  intro i j he
  exact Multiset.inj_on_of_nodup_map (by
      rw [← sum_singletons_eq_map]
      exact hg.1) i (Finset.mem_univ i) j (Finset.mem_univ j) he

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

theorem initial_liveValues (hH : H.Valid) : liveValues (H.before 0) = H.initialBirthValues := by
  simp only [liveValues, groupLivePrimes, hH.1, pendingPrimes, Multiset.map_zero, add_zero,
    activePrimes, multiset_map_sum, Multiset.map_singleton, initialBirthValues]

section
variable (hTask : EdgeLiveConservationTask) (hH : H.Valid)
include hTask hH

theorem liveValues_le_births (i) :
    liveValues (H.before i) ≤ H.birthValues ∧ liveValues (H.after i) ≤ H.birthValues := by
  have he := finite_multiset_growth n H.initialBirthValues
    (fun i => liveValues (H.before i)) (fun i => liveValues (H.after i))
    H.ghostBirthValues H.freshBirthValues (H.initial_liveValues hH)
    (H.ghost_liveValues_le hH) (H.edge_liveValues_le hTask hH) i
  have hf : (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) ≤
      ∑ e, H.freshBirthValues e := by
    apply Finset.sum_le_sum
    intro e _
    split_ifs <;> simp
  exact ⟨he.1.trans (add_le_add (add_le_add (le_refl _) (by
      apply Finset.sum_le_sum
      intro j _
      split_ifs <;> simp)) hf),
    he.2.trans (add_le_add (add_le_add (le_refl _) (by
        apply Finset.sum_le_sum
        intro j _
        split_ifs <;> simp)) hf)⟩

section
variable (hd : H.DistinctBirths) (i : Fin (n + 1))
include hd

theorem liveValues_nodup : (liveValues (H.before i)).Nodup ∧ (liveValues (H.after i)).Nodup :=
  ⟨Multiset.nodup_of_le (H.liveValues_le_births hTask hH i).1 hd,
    Multiset.nodup_of_le (H.liveValues_le_births hTask hH i).2 hd⟩

theorem big_active_injective (g : P.BigGroup) :
    Function.Injective ((H.before i).2.1 g.val) ∧ Function.Injective ((H.after i).2.1 g.val) :=
  ⟨(big_live_structure _ (H.liveValues_nodup hTask hH hd i).1 g).1,
    (big_live_structure _ (H.liveValues_nodup hTask hH hd i).2 g).1⟩

end

end

theorem liveValues_nodup_of_distinct (hH : H.Valid) (hd : H.DistinctBirths) (i) :
    (liveValues (H.before i)).Nodup ∧ (liveValues (H.after i)).Nodup :=
  H.liveValues_nodup EdgeLiveConservationTask_proof hH hd i
