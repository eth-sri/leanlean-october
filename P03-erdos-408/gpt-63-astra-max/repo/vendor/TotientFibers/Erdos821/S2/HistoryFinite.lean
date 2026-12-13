module

public import Erdos821.S2.RankCount
public import Erdos821.S2.HistorySizes

/-! Exact P3 blueprint exports for the equality-rank combinatorics. -/

@[expose] public noncomputable section

namespace Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

theorem distinct_birth_expansion_proof : Erdos821.Blueprint.Graph.distinct_birth_expansion_statement := by
  intro a performed value
  let U : Finset <| Finset <| Finset <| Fin a := Finset.univ.powerset.powerset
  have hfilter : U.filter Erdos821.S2.BirthCollection = U.filter BirthCollection := by
    ext π
    simp only [Finset.mem_filter, BirthCollection, Erdos821.S2.BirthCollection]
  exact Eq.trans (Erdos821.S2.distinct_birth_expansion a performed value) rfl

end Erdos821.Blueprint.Graph

namespace Erdos821.S2Core

/-! Global distinctness is exactly injectivity on the performed addresses. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem sum_fin_dite {M : Type*} [AddCommMonoid M] (b B : ℕ) (hb : b ≤ B) (f : Fin b → M) :
    (∑ h : Fin B, if hh : h.val < b then f ⟨h.val, hh⟩ else 0) = ∑ h : Fin b, f h := by
  induction B, hb using Nat.le_induction with
  | base =>
      simp
  | succ B hb ih =>
      rw [Fin.sum_univ_castSucc]
      grind

theorem sum_singletons_eq_map {α β : Type*} (s : Finset α) (f : α → β) :
    (∑ a ∈ s, ({f a} : Multiset β)) = s.val.map f := by
  simpa using Multiset.sum_map_singleton <| s.val.map f

namespace MemoryHistory
variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

variable (B : ℕ)

section
variable (hH : H.Truncated B)
include hH

theorem birthValues_eq_addresses :
    H.birthValues = ∑ a : BirthAddress P (J + F.ell) n B,
      if H.addressPerformed B a then ({H.addressValue B a} : Multiset ℕ) else 0 := by
  simp only [BirthAddress, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hin (g : P.BigGroup) (h : Fin <| J + F.ell) :
      (if H.addressPerformed B <| .inl (g, h) then
        ({H.addressValue B (.inl (g, h))} : Multiset ℕ) else 0) =
      {(H.before 0 |>.2.1 g.val h).val} := by
    rw [ite_eq_left <| show H.addressPerformed B (.inl (g, h)) from True.intro]
    rfl
  have hf (i : Fin n) (g : P.BigGroup) (h : Fin <| J + F.ell) :
      (if H.addressPerformed B <| .inr <| .inl (i, g, h) then
        ({H.addressValue B (.inr <| .inl (i, g, h))} : Multiset ℕ) else 0) =
      if h ∈ H.freshTargetSlots i g then
        {(permuteActive (H.edge i).2.1 (H.before i.succ) |>.2.1 g.val h).val} else 0 := by
    by_cases hh : h ∈ H.freshTargetSlots i g
    · rw [ite_eq_left <| show H.addressPerformed B (.inr <| .inl (i, g, h)) from hh, ite_eq_left hh]
      rfl
    · rw [ite_eq_right <| show ¬ H.addressPerformed B (.inr <| .inl (i, g, h)) from hh, ite_eq_right hh]
  have hg (i : Fin <| n + 1) (g : P.BigGroup) (h : Fin B) :
      (if H.addressPerformed B <| .inr <| .inr (i, g, h) then
        ({H.addressValue B (.inr <| .inr (i, g, h))} : Multiset ℕ) else 0) =
      if hh : h.val < (H.ghost i |>.2.1 g).val then
        {(H.ghost i |>.2.2 g ⟨h.val, hh⟩).val} else 0 := by
    by_cases hh : h.val < (H.ghost i |>.2.1 g).val
    · rw [ite_eq_left <| show H.addressPerformed B (.inr <| .inr (i, g, h)) from hh, dite_eq_left hh]
      simp only [addressValue, dite_eq_left hh]
    · rw [ite_eq_right <| show ¬ H.addressPerformed B (.inr <| .inr (i, g, h)) from hh, dite_eq_right hh]
  have hb (i : Fin <| n + 1) (g : P.BigGroup) :=
    sum_fin_dite (H.ghost i |>.2.1 g).val B (H.ghostBatch_le B hH i g)
      fun h => ({(H.ghost i |>.2.2 g h).val} : Multiset ℕ)
  simp_rw [hin, hf, hg]
  simp_rw [hb, Finset.sum_ite_mem_eq]
  simp only [birthValues, initialBirthValues, ghostBirthValues, freshBirthValues]
  ac_rfl

theorem birthValues_eq_map :
    H.birthValues = (Finset.univ.filter <| H.addressPerformed B).val.map (H.addressValue B) := by
  rw [H.birthValues_eq_addresses B hH, ← Finset.sum_filter, sum_singletons_eq_map]

theorem distinctBirths_iff_addresses :
    H.DistinctBirths ↔ Set.InjOn (H.addressValue B)
      (Finset.univ.filter <| H.addressPerformed B) := by
  rw [DistinctBirths, H.birthValues_eq_map B hH]
  exact Multiset.nodup_map_iff_inj_on (Finset.univ.filter <| H.addressPerformed B).nodup

end

def performedFin : Finset <| Fin <| Fintype.card <| BirthAddress P (J + F.ell) n B :=
  Finset.univ.filter fun i => H.addressPerformed B <| Fintype.equivFin _ |>.symm i

def valueFin : Fin (Fintype.card <| BirthAddress P (J + F.ell) n B) → ℕ :=
  fun i => H.addressValue B <| Fintype.equivFin _ |>.symm i

theorem distinctBirths_iff_fin (hH : H.Truncated B) :
    H.DistinctBirths ↔ Set.InjOn (H.valueFin B) (H.performedFin B) := by
  rw [H.distinctBirths_iff_addresses B hH]
  constructor
  · intro hd x hx y hy he
    apply Fintype.equivFin (BirthAddress P (J + F.ell) n B) |>.symm.injective
    apply hd
    · simpa [performedFin] using hx
    · simpa [performedFin] using hy
    · exact he
  · intro hd x hx y hy he
    apply Fintype.equivFin (BirthAddress P (J + F.ell) n B) |>.injective
    apply hd
    · simpa [performedFin] using hx
    · simpa [performedFin] using hy
    · simpa [valueFin] using he

/-- The generic equality-rank formula applies to the actual global birth rule. -/
theorem distinct_birth_expansion_history (hH : H.Truncated B) :
    (if H.DistinctBirths then (1 : ℤ) else 0) =
      ∑ π ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        if birthEvent (H.performedFin B) (H.valueFin B) π then birthMobius π else 0 := by
  have he := distinct_birth_expansion_proof _ (H.performedFin B) <| H.valueFin B
  by_cases hd : H.DistinctBirths
  · simpa only [ite_eq_left hd, ite_eq_left <| H.distinctBirths_iff_fin B hH |>.mp hd] using he
  · simpa only [ite_eq_right hd, ite_eq_right fun hf => hd <| H.distinctBirths_iff_fin B hH |>.mpr hf] using he

end MemoryHistory

end

/-! Distinct birth histories have bounded memory independently of ghost batches. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem multiset_card_sum {α ι : Type*} (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  classical
  simp

theorem group_prime_mem_all (g : P.Group) (p : P.Prime g) : p.val ∈ P.allPrimes :=
  Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, p.property⟩

/-- A bounded multiset over a finite alphabet is the image of a bounded
ordered-list representation. This keeps diagonal multiplicities. -/
theorem bounded_multiset_finite (α : Type*) [Finite α] (B : ℕ) :
    Finite {z : Multiset α // z.card ≤ B} := by
  classical
  let mk : (Σ b : Fin (B + 1), Fin b.val → α) → {z : Multiset α // z.card ≤ B} :=
    fun v => ⟨(List.ofFn v.2 : Multiset α), by simpa using Nat.le_of_lt_succ v.1.isLt⟩
  apply Finite.of_surjective mk
  intro z
  let v : List.Vector α z.val.card := ⟨z.val.toList, Multiset.length_toList z.val⟩
  refine ⟨⟨⟨z.val.card, Nat.lt_succ_of_le z.property⟩, v.get⟩, ?_⟩
  apply Subtype.ext
  change (List.ofFn v.get : Multiset α) = z.val
  rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  exact Multiset.coe_toList z.val

abbrev BoundedMemoryState (P : PrimeGroups) (M B : ℕ) :=
  {s : P.MemoryState M // P.memorySize s ≤ B}

theorem bounded_memoryState_finite (P : PrimeGroups) (M B : ℕ) :
    Finite <| BoundedMemoryState P M B := by
  classical
  let (g : P.BigGroup) :=
    bounded_multiset_finite (P.Particle g.val) B
  let enc : BoundedMemoryState P M B →
      P.SmallResidues × P.Labels M × ((g : P.BigGroup) → {z : P.Memory g.val // z.card ≤ B}) :=
    fun s => (s.val.1, s.val.2.1, fun g => ⟨s.val.2.2 g, by
      have hg : (s.val.2.2 g).card ≤ P.memorySize s.val := by
        unfold PrimeGroups.memorySize
        exact Finset.single_le_sum (f := fun h => s.val.2.2 h |>.card)
          (fun _ _ => Nat.zero_le _) <| Finset.mem_univ g
      exact hg.trans s.property⟩)
  apply Finite.of_injective enc
  intro s t he
  apply Subtype.ext
  have ha := congrArg (·.2.1) he
  exact Prod.ext (congrArg (fun z => z.1) he) <| Prod.ext ha <| by
    funext g
    exact congrArg (fun z => z.2.2 g |>.val) he

section
variable (A : Model F P J m) (n B : ℕ)

abbrev BoundedHistoryData :=
  Σ before : Fin (n + 1) → BoundedMemoryState P (J + F.ell) B,
    Σ after : Fin (n + 1) → BoundedMemoryState P (J + F.ell) B,
      ((i : Fin <| n + 1) → GhostChoice (before i).val (after i).val) ×
        ((i : Fin n) → EdgeChoice A (after i.castSucc).val)

theorem truncated_history_finite :
    Finite {H : MemoryHistory A n // H.Truncated B} := by
  classical
  let : Finite <| BoundedMemoryState P (J + F.ell) B := bounded_memoryState_finite P _ B
  let : Fintype <| BoundedMemoryState P (J + F.ell) B := Fintype.ofFinite _
  let (s t : P.MemoryState <| J + F.ell) : Fintype <| GhostChoice s t := inferInstance
  let (s : P.MemoryState <| J + F.ell) : Fintype <| EdgeChoice A s := inferInstance
  let mk : BoundedHistoryData A n B → {H : MemoryHistory A n // H.Truncated B} :=
    fun d => ⟨⟨(fun i => d.1 i |>.val), (fun i => d.2.1 i |>.val), d.2.2.1, d.2.2.2⟩,
      fun i => ⟨d.1 i |>.property, d.2.1 i |>.property⟩⟩
  apply Finite.of_surjective mk
  intro H
  refine ⟨⟨(fun i => ⟨H.val.before i, H.property i |>.1⟩),
    (fun i => ⟨H.val.after i, H.property i |>.2⟩), H.val.ghost, H.val.edge⟩, ?_⟩
  apply Subtype.ext
  rfl

end

namespace MemoryHistory
variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

theorem ghostBirthValues_card (i : Fin <| n + 1) : (H.ghostBirthValues i).card = ghostBirthCount (H.ghost i) := by
  simp [ghostBirthValues, ghostBirthCount]

theorem totalGhostBirths_le_card : H.totalGhostBirths ≤ H.birthValues.card := by
  simp only [birthValues, Multiset.card_add, multiset_card_sum, H.ghostBirthValues_card, totalGhostBirths]
  omega

theorem birthValues_subset_allprimes : H.birthValues ⊆ P.allPrimes.val := by
  intro p hp
  simp only [birthValues, Multiset.mem_add] at hp
  rcases hp with (hp | hp) | hp
  · simp only [initialBirthValues, Multiset.mem_sum, Finset.mem_univ, true_and,
      Multiset.mem_singleton] at hp
    obtain ⟨g, i, rfl⟩ := hp
    apply group_prime_mem_all
  · simp only [Multiset.mem_sum, Finset.mem_univ, true_and, ghostBirthValues,
      Multiset.mem_singleton] at hp
    obtain ⟨i, g, h, rfl⟩ := hp
    apply group_prime_mem_all
  · simp only [Multiset.mem_sum, Finset.mem_univ, true_and, freshBirthValues,
      Multiset.mem_singleton] at hp
    obtain ⟨i, g, h, _, rfl⟩ := hp
    apply group_prime_mem_all

theorem birthValues_card_le (hH : H.DistinctBirths) : H.birthValues.card ≤ P.allPrimes.card := by
  exact Multiset.card_le_card <| Multiset.le_iff_subset hH |>.mpr H.birthValues_subset_allprimes

/-- This bound makes the exact distinct-history sum a finite object.
Actual finiteness of the history index type is proved separately. -/
theorem distinct_truncated (hH : H.Valid) (hd : H.DistinctBirths) :
    H.Truncated <| P.allPrimes.card + n * ((J + F.ell) * Fintype.card P.BigGroup) := by
  intro i
  have hb := H.size_le_births_stores hH i
  have ht := H.totalGhostBirths_le_card.trans <| H.birthValues_card_le hd
  have hi : i.val ≤ n := by omega
  have hc := Nat.mul_le_mul_right ((J + F.ell) * Fintype.card P.BigGroup) hi
  constructor <;> omega

theorem valid_distinct_finite (A : Model F P J m) (n : ℕ) :
    Finite {H : MemoryHistory A n // H.Valid ∧ H.DistinctBirths} := by
  classical
  let B := P.allPrimes.card + n * ((J + F.ell) * Fintype.card P.BigGroup)
  let := truncated_history_finite A n B
  let enc : {H : MemoryHistory A n // H.Valid ∧ H.DistinctBirths} →
      {H : MemoryHistory A n // H.Truncated B} :=
    fun H => ⟨H.val, H.val.distinct_truncated H.property.1 H.property.2⟩
  apply Finite.of_injective enc
  intro H K he
  grind

end MemoryHistory

abbrev ValidDistinctHistory (A : Model F P J m) (n : ℕ) :=
  {H : MemoryHistory A n // H.Valid ∧ H.DistinctBirths}

instance (A : Model F P J m) (n : ℕ) : Finite <| ValidDistinctHistory A n :=
  MemoryHistory.valid_distinct_finite A n

instance (A : Model F P J m) (n : ℕ) : Fintype <| ValidDistinctHistory A n := Fintype.ofFinite _

theorem distinctMemoryExpression_eq_finite_sum (A : Model F P J m) (n : ℕ) (rho theta : ℝ) :
    distinctMemoryExpression A n rho theta = ∑ H : ValidDistinctHistory A n, H.val.Weight rho theta := by
  have hs : Function.support (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.DistinctBirths then H.Weight rho theta else 0) ⊆
      {H | H.Valid ∧ H.DistinctBirths} := by
    intro H hH
    change (if H.Valid ∧ H.DistinctBirths then H.Weight rho theta else 0) ≠ 0 at hH
    by_contra hn
    exact hH <| ite_eq_right hn
  unfold distinctMemoryExpression
  rw [← tsum_subtype_eq_of_support_subset hs]
  change (∑' H : ValidDistinctHistory A n,
    if H.val.Valid ∧ H.val.DistinctBirths then H.val.Weight rho theta else 0) = _
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro H _
  exact ite_eq_left H.property

end Erdos821.S2Core
