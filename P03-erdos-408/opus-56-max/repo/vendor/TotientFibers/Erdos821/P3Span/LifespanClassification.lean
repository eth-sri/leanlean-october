module

public import Erdos821.S2.LifespanClassificationTask
public import Erdos821.P3Live.Anchors
public import Erdos821.S2.PrimeIndices

/-! The actual history has one contiguous lifetime for each big prime. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

section
variable (i : Fin (n + 1))

def birthPrefixBefore  :=
  H.initialBirthValues +
    (∑ j : Fin (n + 1), if j.val < i.val then H.ghostBirthValues j else 0) +
    ∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0

def birthPrefixAfter  :=
  H.initialBirthValues +
    (∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0) +
    ∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0

end

theorem liveValues_prefix (hH : H.Valid) (i) :
    liveValues (H.before i) ≤ H.birthPrefixBefore i ∧
      liveValues (H.after i) ≤ H.birthPrefixAfter i := finite_multiset_growth n H.initialBirthValues
    (fun i => liveValues (H.before i)) (fun i => liveValues (H.after i))
    H.ghostBirthValues H.freshBirthValues (H.initial_liveValues hH)
    (H.ghost_liveValues_le hH) (H.edge_liveValues_le EdgeLiveConservationTask_proof hH) i

section
variable (i : Fin (n + 1))

private theorem ghostPrefix_le_all :
    (∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0) ≤
      ∑ j : Fin (n + 1), H.ghostBirthValues j := by
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> simp

private theorem freshPrefix_lt_le_all :
    (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) ≤
      ∑ e : Fin n, H.freshBirthValues e := by
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> simp

end

private theorem freshPrefix_le_all (i : Fin n) :
    (∑ e : Fin n, if e.val ≤ i.val then H.freshBirthValues e else 0) ≤
      ∑ e : Fin n, H.freshBirthValues e := by
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> simp

theorem birthPrefixBefore_add_ghost_le (i) :
    H.birthPrefixBefore i + H.ghostBirthValues i ≤ H.birthValues := by
  have hid :
      (∑ j : Fin (n + 1), if j.val < i.val then H.ghostBirthValues j else 0) +
          H.ghostBirthValues i =
        ∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0 :=
    (sum_fin_through (n + 1) H.ghostBirthValues i).symm
  have hg := H.ghostPrefix_le_all i
  have hf := H.freshPrefix_lt_le_all i
  calc
    _ = H.initialBirthValues +
        (∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0) +
        ∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0 := by
          simp only [birthPrefixBefore]
          grind
    _ ≤ H.initialBirthValues + ∑ j : Fin (n + 1), H.ghostBirthValues j +
        ∑ e : Fin n, H.freshBirthValues e := by
          gcongr
    _ = H.birthValues := rfl

theorem birthPrefixAfter_add_fresh_le (i) :
    H.birthPrefixAfter i.castSucc + H.freshBirthValues i ≤ H.birthValues := by
  have hid :
      (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) +
          H.freshBirthValues i =
        ∑ e : Fin n, if e.val ≤ i.val then H.freshBirthValues e else 0 :=
    (sum_fin_through n H.freshBirthValues i).symm
  have hg := H.ghostPrefix_le_all i.castSucc
  have hf := H.freshPrefix_le_all i
  calc
    _ = H.initialBirthValues +
        (∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then H.ghostBirthValues j else 0) +
        ∑ e : Fin n, if e.val ≤ i.val then H.freshBirthValues e else 0 := by
          simp only [birthPrefixAfter]
          grind
    _ ≤ H.initialBirthValues + ∑ j : Fin (n + 1), H.ghostBirthValues j +
        ∑ e : Fin n, H.freshBirthValues e := by
          gcongr
    _ = H.birthValues := rfl

theorem birthPrefixBefore_ghost_disjoint (hd : H.DistinctBirths) (i) :
    Disjoint (H.birthPrefixBefore i) (H.ghostBirthValues i) := (Multiset.nodup_add.mp (Multiset.nodup_of_le (H.birthPrefixBefore_add_ghost_le i) hd)).2.2

theorem birthPrefixAfter_fresh_disjoint (hd : H.DistinctBirths) (i) :
    Disjoint (H.birthPrefixAfter i.castSucc) (H.freshBirthValues i) := (Multiset.nodup_add.mp (Multiset.nodup_of_le (H.birthPrefixAfter_add_fresh_le i) hd)).2.2

theorem birthPrefixAfter_mono (i j) (hij : i ≤ j) :
    H.birthPrefixAfter i ≤ H.birthPrefixAfter j := by
  have hg :
      (∑ k : Fin (n + 1), if k.val ≤ i.val then H.ghostBirthValues k else 0) ≤
        ∑ k : Fin (n + 1), if k.val ≤ j.val then H.ghostBirthValues k else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hj : k.val ≤ j.val <;> by_cases hi : k.val ≤ i.val <;>
      simp [hi, hj]; omega
  have hf :
      (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) ≤
        ∑ e : Fin n, if e.val < j.val then H.freshBirthValues e else 0 := by
    apply Finset.sum_le_sum
    intro e _
    by_cases hj : e.val < j.val <;> by_cases hi : e.val < i.val <;>
      simp [hi, hj]; omega
  unfold birthPrefixAfter
  gcongr

theorem birthPrefixAfter_castSucc_le_before_succ (i : Fin n) :
    H.birthPrefixAfter i.castSucc ≤ H.birthPrefixBefore i.succ := by
  unfold birthPrefixAfter birthPrefixBefore
  rw [show (∑ k : Fin (n + 1), if k.val ≤ i.castSucc.val then H.ghostBirthValues k else 0) = ∑ k : Fin (n + 1), if k.val < i.succ.val then H.ghostBirthValues k else 0 by simp]
  exact add_le_add (add_le_add (le_refl _) le_rfl) (by
      apply Finset.sum_le_sum
      intro e _
      by_cases hlt : e.val < i.val
      · grind
      · simp [hlt])

theorem birthPrefixAfter_le_before_of_lt (b j) (hbj : b < j) :
    H.birthPrefixAfter b ≤ H.birthPrefixBefore j := by
  have hg :
      (∑ k : Fin (n + 1), if k.val ≤ b.val then H.ghostBirthValues k else 0) ≤
        ∑ k : Fin (n + 1), if k.val < j.val then H.ghostBirthValues k else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hleft : k.val ≤ b.val
    · grind
    · simp [hleft]
  have hf :
      (∑ e : Fin n, if e.val < b.val then H.freshBirthValues e else 0) ≤
        ∑ e : Fin n, if e.val < j.val then H.freshBirthValues e else 0 := by
    apply Finset.sum_le_sum
    intro e _
    by_cases hleft : e.val < b.val
    · grind
    · simp [hleft]
  unfold birthPrefixAfter birthPrefixBefore
  gcongr

theorem no_ghost_birth_after_prefix_lt (hd : H.DistinctBirths)
    (b j) (hbj : b < j) {p } (hp : p ∈ H.birthPrefixAfter b) :
    p ∉ H.ghostBirthValues j := (Multiset.disjoint_left.mp (H.birthPrefixBefore_ghost_disjoint hd j)) (Multiset.mem_of_le (H.birthPrefixAfter_le_before_of_lt b j hbj) hp)

theorem ghost_live_predecessor_lt (hH : H.Valid) (hd : H.DistinctBirths)
    (b j) (hbj : b < j) {p }
    (hp : p ∈ H.birthPrefixAfter b) (hNext : p ∈ liveValues (H.after j)) :
    p ∈ liveValues (H.before j) := by
  have hnot := H.no_ghost_birth_after_prefix_lt hd b j hbj hp
  have hmem := Multiset.mem_of_le (H.ghost_liveValues_le hH j) hNext
  grind

theorem activePrime_iff_visit (i) (g) (p : P.Prime g.val) :
    p ∈ activePrimes (H.before i).2.1 g.val ↔ i ∈ H.toResiduePath.activeVisits g p := by
  simp [activePrimes, ResiduePath.activeVisits, MemoryHistory.toResiduePath, eq_comm]

section
variable (hd : H.DistinctBirths) (b : Fin (n + 1)) (i : Fin n) (hbi : b ≤ i.castSucc) {p : ℕ} (hp : p ∈ H.birthPrefixAfter b)
include hd b hbi hp

theorem no_fresh_after_prefix :
    p ∉ H.freshBirthValues i := (Multiset.disjoint_left.mp (H.birthPrefixAfter_fresh_disjoint hd i)) (Multiset.mem_of_le (H.birthPrefixAfter_mono b i.castSucc hbi) hp)

theorem no_ghost_after_prefix :
    p ∉ H.ghostBirthValues i.succ := (Multiset.disjoint_left.mp (H.birthPrefixBefore_ghost_disjoint hd i.succ)) (Multiset.mem_of_le
        ((H.birthPrefixAfter_mono b i.castSucc hbi).trans
          (H.birthPrefixAfter_castSucc_le_before_succ i)) hp)

end

section
variable (hH : H.Valid) (hd : H.DistinctBirths) (b : Fin (n + 1)) (i : Fin n) (hbi : b ≤ i.castSucc) {p : ℕ} (hp : p ∈ H.birthPrefixAfter b)
include hH hd b hbi hp

theorem edge_live_predecessor (hNext : p ∈ liveValues (H.before i.succ)) :
    p ∈ liveValues (H.after i.castSucc) := by
  have hnot := H.no_fresh_after_prefix hd b i hbi hp
  have hmem := Multiset.mem_of_le (H.edge_liveValues_le EdgeLiveConservationTask_proof hH i) hNext
  grind

theorem ghost_live_predecessor (hNext : p ∈ liveValues (H.after i.succ)) :
    p ∈ liveValues (H.before i.succ) := by
  have hnot := H.no_ghost_after_prefix hd b i hbi hp
  have hmem := Multiset.mem_of_le (H.ghost_liveValues_le hH i.succ) hNext
  grind

end

theorem birthPrefixBefore_le_after (i) :
    H.birthPrefixBefore i ≤ H.birthPrefixAfter i := by
  have hg :
      (∑ k : Fin (n + 1), if k.val < i.val then H.ghostBirthValues k else 0) ≤
        ∑ k : Fin (n + 1), if k.val ≤ i.val then H.ghostBirthValues k else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hlt : k.val < i.val <;> by_cases hle : k.val ≤ i.val <;>
      simp [hlt, hle]; omega
  unfold birthPrefixBefore birthPrefixAfter
  gcongr

section
variable {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup)

/-- The finite global live-prime multiset contains every prime in one group. -/
theorem groupLive_mem_liveValues
    {p } (hp : p ∈ groupLivePrimes s g) : p.val ∈ liveValues s := Multiset.mem_of_le (by
      unfold liveValues
      exact Finset.single_le_sum (f := fun h => (groupLivePrimes s h).map Subtype.val)
        (fun _ _ => Multiset.zero_le _) (Finset.mem_univ g)) (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)

/-- A numerical prime in the global live multiset belongs to its unique group. -/
theorem liveValues_mem_groupLive
    (p) (hp : p.val ∈ liveValues s) : p ∈ groupLivePrimes s g := by
  simp only [liveValues, Multiset.mem_sum, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨h, hp⟩
  rcases Multiset.mem_map.mp hp with ⟨q, hq, hval⟩
  have hgroup : h.val = g.val := by
    by_contra hne
    exact (Finset.disjoint_left.mp (P.disjoint h.val g.val hne)) q.property (by grind)
  grind

end

section
variable (g : P.BigGroup) (p : P.Prime g.val)

def liveVisits  :=
  Finset.univ.filter (fun i =>
    p.val ∈ liveValues (H.before i) ∨ p.val ∈ liveValues (H.after i))

def lifeSpan : PrimeSpan n := by
  classical
  let L := H.liveVisits g p
  exact if h : L.Nonempty then some (L.min' h, L.max' h) else none

end

def lifeAssignment : LifespanAssignment P n := fun g p => H.lifeSpan g p

theorem liveVisits_mem {g } {p } {i }
    (hi : i ∈ H.liveVisits g p) :
    p.val ∈ liveValues (H.before i) ∨ p.val ∈ liveValues (H.after i) :=
  (Finset.mem_filter.mp hi).2

theorem activeVisits_subset_liveVisits (g) (p) :
    H.toResiduePath.activeVisits g p ⊆ H.liveVisits g p := by
  intro i hi
  have hlabel : ∃ j : Fin (J + F.ell), (H.before i).2.1 g.val j = p := by
    change i ∈ Finset.univ.filter
      (fun i => ∃ j : Fin (J + F.ell), (H.before i).2.1 g.val j = p) at hi
    grind
  obtain ⟨j, hj⟩ := hlabel
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl (groupLive_mem_liveValues _ g (Multiset.mem_add.mpr (Or.inl (by
              unfold activePrimes
              simp only [Multiset.mem_sum]
              exact ⟨j, Finset.mem_univ j, Multiset.mem_singleton.mpr hj.symm⟩))))⟩

theorem slotPrimes_mem_active {M : ℕ} (a : P.Labels M) (g : P.Group)
    (B) {p : P.Prime g} (hp : p ∈ slotPrimes (a g) B) :
    p ∈ activePrimes a g := by
  rw [slotPrimes_eq_val_map] at hp
  rcases Multiset.mem_map.mp hp with ⟨i, hi, hpi⟩
  unfold activePrimes
  simp only [Multiset.mem_sum]
  exact ⟨i, Finset.mem_univ i, Multiset.mem_singleton.mpr hpi.symm⟩

section
variable (hH : H.Valid) (hd : H.DistinctBirths)
include hH hd

section
variable (i : Fin n) (g : P.BigGroup) (p : P.Prime g.val)

theorem edge_pending_live_backward
    (hp : p ∈ pendingPrimes ((H.before i.succ).2.2 g)) :
    p.val ∈ liveValues (H.after i.castSucc) := by
  let ss := permuteActive (H.edge i).1 (H.after i.castSucc)
  let tt := permuteActive (H.edge i).2.1 (H.before i.succ)
  let ν := A.pattern (H.edge i).2.2.1
  let u := (H.edge i).2.2.2.1
  let c := (H.edge i).2.2.2.2
  have hpT : p ∈ pendingPrimes (tt.2.2 g) := by simpa [tt, permuteActive] using hp
  have hND := H.liveValues_nodup_of_distinct hH hd i.succ
  have hL : p ∈ activePrimes tt.2.1 g.val + pendingPrimes (tt.2.2 g) +
      slotPrimes (ss.2.1 g.val) (unsharedDroppedSlots ν g.val (c.1 g)) := by
    grind
  rw [EdgeLiveConservationTask_proof F P J m A ν (edgeForward i) u
        ss tt c ((hH.2.2.2 i).1) g] at hL
  rcases Multiset.mem_add.mp hL with hS | hTD
  · rcases Multiset.mem_add.mp hS with hSA | hSP
    · exact groupLive_mem_liveValues _ g (by
          unfold groupLivePrimes
          exact Multiset.mem_add.mpr (Or.inl (by simpa [ss, permuteActive, activePrimes_act] using hSA)))
    · exact groupLive_mem_liveValues _ g (by
          unfold groupLivePrimes
          exact Multiset.mem_add.mpr (Or.inr (by simpa [ss, permuteActive] using hSP)))
  · exact False.elim ((Multiset.disjoint_left.mp (by simpa [tt, permuteActive, activePrimes_act] using (big_live_structure (H.before i.succ) hND.1 g).2.2)) (slotPrimes_mem_active tt.2.1 g.val _ hTD) hpT)

theorem edge_pending_live_forward
    (hp : p ∈ pendingPrimes ((H.after i.castSucc).2.2 g)) :
    p.val ∈ liveValues (H.before i.succ) := by
  let ss := permuteActive (H.edge i).1 (H.after i.castSucc)
  let tt := permuteActive (H.edge i).2.1 (H.before i.succ)
  let ν := A.pattern (H.edge i).2.2.1
  let u := (H.edge i).2.2.2.1
  let c := (H.edge i).2.2.2.2
  have hcons := EdgeLiveConservationTask_proof F P J m A ν (edgeForward i) u
    ss tt c ((hH.2.2.2 i).1) g
  have hpS : p ∈ pendingPrimes (ss.2.2 g) := by simpa [ss, permuteActive] using hp
  have hND := H.liveValues_nodup_of_distinct hH hd i.castSucc
  have hR : p ∈ activePrimes ss.2.1 g.val + pendingPrimes (ss.2.2 g) +
      slotPrimes (tt.2.1 g.val) (unsharedDroppedSlots ν g.val (c.2.1 g)) := by
    grind
  rcases Multiset.mem_add.mp (show p ∈ activePrimes tt.2.1 g.val + pendingPrimes (tt.2.2 g) + slotPrimes (ss.2.1 g.val) (unsharedDroppedSlots ν g.val (c.1 g)) by simpa only [hcons] using hR) with hT | hSD
  · rcases Multiset.mem_add.mp hT with hTA | hTP
    · have hgroup : p ∈ groupLivePrimes (H.before i.succ) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inl (by simpa [tt, permuteActive, activePrimes_act] using hTA))
      exact groupLive_mem_liveValues (H.before i.succ) g hgroup
    · have hgroup : p ∈ groupLivePrimes (H.before i.succ) g := by
        unfold groupLivePrimes
        exact Multiset.mem_add.mpr (Or.inr (by simpa [tt, permuteActive] using hTP))
      exact groupLive_mem_liveValues (H.before i.succ) g hgroup
  · have hActive : p ∈ activePrimes ss.2.1 g.val := slotPrimes_mem_active ss.2.1 g.val _ hSD
    exact False.elim ((Multiset.disjoint_left.mp (by simpa [ss, permuteActive, activePrimes_act] using (big_live_structure (H.after i.castSucc) hND.2 g).2.2)) hActive hpS)

end

section
variable (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)

theorem no_pendingBefore_min :
    p ∉ pendingPrimes ((H.before ((H.liveVisits g p).min' hL)).2.2 g) := by
  let b := (H.liveVisits g p).min' hL
  intro hp
  by_cases hb0 : b = 0
  · have hzeroP : pendingPrimes ((H.before 0).2.2 g) = 0 := by
      calc
        _ = _ := congrArg pendingPrimes (hH.1 g)
        _ = 0 := by simp [pendingPrimes]
    grind
  · have hbpos : 0 < b.val := by
      grind
    let e : Fin n := ⟨b.val - 1, by omega⟩
    have he : e.succ = b := by
      grind
    have hmin : b ≤ e.castSucc := Finset.min'_le _ _ (show e.castSucc ∈ H.liveVisits g p from Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (H.edge_pending_live_backward hH hd e g p (by grind))⟩)
    grind

theorem no_pendingAfter_max :
    p ∉ pendingPrimes ((H.after ((H.liveVisits g p).max' hL)).2.2 g) := by
  let s := (H.liveVisits g p).max' hL
  intro hp
  by_cases hlast : s = Fin.last n
  · have hzeroP : pendingPrimes ((H.after (Fin.last n)).2.2 g) = 0 := by
      calc
        _ = _ := congrArg pendingPrimes (hH.2.1 g)
        _ = 0 := by simp [pendingPrimes]
    grind
  · let e : Fin n := ⟨s.val, by grind⟩
    have he : e.castSucc = s := Fin.ext rfl
    have hmax : e.succ ≤ s := Finset.le_max' _ _ (show e.succ ∈ H.liveVisits g p from Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (H.edge_pending_live_forward hH hd e g p (by grind))⟩)
    grind

theorem first_noactive_pendingAfter
    (hAct : p ∉ activePrimes (H.before ((H.liveVisits g p).min' hL)).2.1 g.val) :
    p ∈ pendingPrimes ((H.after ((H.liveVisits g p).min' hL)).2.2 g) := by
  let b := (H.liveVisits g p).min' hL
  have hActAfter : p ∉ activePrimes (H.after b).2.1 g.val := by
    have heq := (hH.2.2.1 b).2.1
    grind
  have hBeforeNot : p ∉ pendingPrimes ((H.before b).2.2 g) := by
    simpa [b] using H.no_pendingBefore_min hH hd g p hL
  rcases H.liveVisits_mem (Finset.min'_mem (H.liveVisits g p) hL) with hBefore | hAfter
  · rcases Multiset.mem_add.mp (liveValues_mem_groupLive _ g p hBefore) with hActive | hPending
    · grind
    grind
  · rcases Multiset.mem_add.mp (liveValues_mem_groupLive _ g p hAfter) with hActive | hPending
    · grind
    · exact hPending

theorem last_noactive_pendingBefore
    (hAct : p ∉ activePrimes (H.before ((H.liveVisits g p).max' hL)).2.1 g.val) :
    p ∈ pendingPrimes ((H.before ((H.liveVisits g p).max' hL)).2.2 g) := by
  let s := (H.liveVisits g p).max' hL
  have hActAfter : p ∉ activePrimes (H.after s).2.1 g.val := by
    have heq := (hH.2.2.1 s).2.1
    grind
  have hAfterNot : p ∉ pendingPrimes ((H.after s).2.2 g) := by
    simpa [s] using H.no_pendingAfter_max hH hd g p hL
  rcases H.liveVisits_mem (Finset.max'_mem (H.liveVisits g p) hL) with hBefore | hAfter
  · rcases Multiset.mem_add.mp (liveValues_mem_groupLive _ g p hBefore) with hActive | hPending
    · grind
    · exact hPending
  · rcases Multiset.mem_add.mp (liveValues_mem_groupLive _ g p hAfter) with hActive | hPending
    · grind
    grind

theorem ghostBirth_particle_zero_at_first
    (hAct : p ∉ activePrimes (H.before ((H.liveVisits g p).min' hL)).2.1 g.val) :
    ∃ z ∈ (H.after ((H.liveVisits g p).min' hL)).2.2 g,
      z.1 = p ∧ z.2 = 0 := by
  let b := (H.liveVisits g p).min' hL
  rcases Multiset.mem_map.mp (H.first_noactive_pendingAfter hH hd g p hL hAct) with ⟨z, hzAfter, hzPrime⟩
  have hEq := ((hH.2.2.1 b).2.2 g).2
  rcases Multiset.mem_add.mp (show z ∈ deleteMemoryIndices ((H.before b).2.2 g) ((H.ghost b).1 g) + zeroBirthBatch ((H.ghost b).2.2 g) by grind) with hzDel | hzBirth
  · have hpart := memory_indices_partition ((H.before b).2.2 g) ((H.ghost b).1 g)
    have hpBefore : p ∈ pendingPrimes ((H.before b).2.2 g) :=
      Multiset.mem_map.mpr ⟨z, Multiset.mem_of_le (by
              have hle := Multiset.le_add_right
                (deleteMemoryIndices ((H.before b).2.2 g) ((H.ghost b).1 g))
                (((H.ghost b).1 g).val.map (memoryEntry ((H.before b).2.2 g)))
              grind) hzDel, hzPrime⟩
    have hnone := H.no_pendingBefore_min hH hd g p hL
    grind
  · obtain ⟨j, hzEq⟩ := (zeroBirthBatch_mem _ _).mp hzBirth
    exact ⟨z, Multiset.mem_of_le (Eq.mp (congrArg (fun m =>
              zeroBirthBatch ((H.ghost b).2.2 g) ≤ m) hEq) (Multiset.le_add_left _ _)) hzBirth, hzPrime, by rw [hzEq]⟩

theorem ghostStop_particle_zero_at_last
    (hAct : p ∉ activePrimes (H.before ((H.liveVisits g p).max' hL)).2.1 g.val) :
    ∃ z ∈ (H.before ((H.liveVisits g p).max' hL)).2.2 g,
      z.1 = p ∧ z.2 = 0 := by
  let s := (H.liveVisits g p).max' hL
  rcases Multiset.mem_map.mp (H.last_noactive_pendingBefore hH hd g p hL hAct) with ⟨z, hzBefore, hzPrime⟩
  have hGhost := (hH.2.2.1 s).2.2 g
  have hzNotAfter : z ∉ (H.after s).2.2 g := by
    intro hz
    have hpAfter : p ∈ pendingPrimes ((H.after s).2.2 g) :=
      Multiset.mem_map.mpr ⟨z, hz, hzPrime⟩
    exact (H.no_pendingAfter_max hH hd g p hL) (by grind)
  rcases Multiset.mem_add.mp (show z ∈ deleteMemoryIndices ((H.before s).2.2 g) ((H.ghost s).1 g) + ((H.ghost s).1 g).val.map (memoryEntry ((H.before s).2.2 g)) by
      rwa [memory_indices_partition]) with hzDel | hzSelected
  · grind
  · rcases Multiset.mem_map.mp hzSelected with ⟨j, hj, hzj⟩
    exact ⟨z, hzBefore, hzPrime, by
        rw [← hzj]
        simpa [zeroMemoryIndices] using (Finset.mem_filter.mp (hGhost.1 (by simpa using hj))).2⟩

end

end

section
variable (hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i)) (g : P.BigGroup) (p : P.Prime g.val) (i : Fin (n + 1))
include hAnch

theorem active_anchor_hit
    (hi : i ∈ H.toResiduePath.activeVisits g p) :
    H.toResiduePath.offset i = (H.anchorOffset p.val : ZMod p.val) := by
  obtain ⟨j, hj⟩ := show ∃ j : Fin (J + F.ell), (H.before i).2.1 g.val j = p by
      change i ∈ Finset.univ.filter
        (fun i => ∃ j : Fin (J + F.ell), (H.before i).2.1 g.val j = p) at hi
      grind
  have h := (hAnch i).1.1 g j
  grind

section
variable (z : P.Particle g.val)

theorem birthAnchor_zero (hz : z ∈ (H.after i).2.2 g)
    (hp : z.1 = p) (hz0 : z.2 = 0) :
    ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) = 0 := by
  have hInv := (hAnch i).2.2 g z hz
  grind

theorem stopAnchor_zero (hz : z ∈ (H.before i).2.2 g)
    (hp : z.1 = p) (hz0 : z.2 = 0) :
    ((H.toResiduePath.offset i - H.anchorOffset p.val : ℤ) : ZMod p.val) = 0 := by
  have hInv := (hAnch i).1.2 g z hz
  grind

end

end

section
variable (hH : H.Valid)
include hH

theorem birthPrefixAfter_at_first (g) (p)
    (hL : (H.liveVisits g p).Nonempty) :
    p.val ∈ H.birthPrefixAfter ((H.liveVisits g p).min' hL) := by
  let b := (H.liveVisits g p).min' hL
  rcases H.liveVisits_mem (Finset.min'_mem (H.liveVisits g p) hL) with hBefore | hAfter
  · exact Multiset.mem_of_le (H.birthPrefixBefore_le_after b) (Multiset.mem_of_le ((H.liveValues_prefix hH b).1) hBefore)
  · exact Multiset.mem_of_le (H.liveValues_prefix hH b).2 hAfter

section
variable (hd : H.DistinctBirths)
include hd

section
variable (hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i)) (g : P.BigGroup) (p : P.Prime g.val) (hL : (H.liveVisits g p).Nonempty)
include hAnch

theorem firstOffset_eq_anchor :
    H.toResiduePath.offset ((H.liveVisits g p).min' hL) =
      (H.anchorOffset p.val : ZMod p.val) := by
  let b := (H.liveVisits g p).min' hL
  by_cases hAct : p ∈ activePrimes (H.before b).2.1 g.val
  · exact H.active_anchor_hit hAnch g p b ((H.activePrime_iff_visit b g p).mp hAct)
  · obtain ⟨z, hz, hzp, hz0⟩ := H.ghostBirth_particle_zero_at_first hH hd g p hL (by omega)
    have hzero := H.birthAnchor_zero hAnch g p b z hz hzp hz0
    grind

theorem lastOffset_eq_anchor :
    H.toResiduePath.offset ((H.liveVisits g p).max' hL) =
      (H.anchorOffset p.val : ZMod p.val) := by
  let s := (H.liveVisits g p).max' hL
  by_cases hAct : p ∈ activePrimes (H.before s).2.1 g.val
  · exact H.active_anchor_hit hAnch g p s ((H.activePrime_iff_visit s g p).mp hAct)
  · obtain ⟨z, hz, hzp, hz0⟩ := H.ghostStop_particle_zero_at_last hH hd g p hL (by omega)
    have hzero := H.stopAnchor_zero hAnch g p s z hz hzp hz0
    grind

end

theorem lifeAssignment_lifespanValid
    (hAnchor : HistoryAnchorTask) : H.toResiduePath.lifespanValid H.lifeAssignment := by
  let hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i) :=
    hAnchor F P J m n A H hH hd
  intro g p
  by_cases hL : (H.liveVisits g p).Nonempty
  · let L := H.liveVisits g p
    let birth := L.min' hL
    let stop := L.max' hL
    rw [show H.lifeAssignment g p = some (birth, stop) by simp [lifeAssignment, lifeSpan, L, birth, stop, hL]]
    unfold ResiduePath.spanValid
    refine ⟨Finset.min'_le L stop (Finset.max'_mem L hL), ?_, ?_, ?_, ?_⟩
    · intro hEmpty
      by_contra hlt
      have hEq : birth = stop := le_antisymm (Finset.min'_le L stop (Finset.max'_mem L hL)) (not_lt.mp hlt)
      have hNoAct : p ∉ activePrimes (H.before birth).2.1 g.val := by
        intro hAct
        have hVisit := (H.activePrime_iff_visit birth g p).mp hAct
        grind
      have hBirthPending := H.first_noactive_pendingAfter hH hd g p hL (by omega)
      have hStopNoPending := H.no_pendingAfter_max hH hd g p hL
      grind
    · intro i hi
      have hmem := H.activeVisits_subset_liveVisits g p hi
      exact ⟨Finset.min'_le L i hmem, Finset.le_max' L i hmem⟩
    · have hBirth := H.firstOffset_eq_anchor hH hd hAnch g p hL
      have hStop := H.lastOffset_eq_anchor hH hd hAnch g p hL
      grind
    · intro i hi
      have hBirth := H.firstOffset_eq_anchor hH hd hAnch g p hL
      have hHit := H.active_anchor_hit hAnch g p i hi
      grind
  · rw [show H.lifeAssignment g p = none by simp [lifeAssignment, lifeSpan, hL]]
    unfold ResiduePath.spanValid
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hL ⟨i, H.activeVisits_subset_liveVisits g p hi⟩

theorem live_interval_global (p) :
    ∀ j, ∀ b, b ≤ j →
      p ∈ H.birthPrefixAfter b →
      p ∈ liveValues (H.before j) ∨ p ∈ liveValues (H.after j) →
      ∀ k, b ≤ k → k ≤ j →
        p ∈ liveValues (H.before k) ∨ p ∈ liveValues (H.after k) := by
  intro j
  induction j using Fin.induction with
  | zero =>
      simp
  | succ j ih =>
      intro b hbj hp hEnd k hbk hkj
      by_cases hke : k = j.succ
      · grind
      · have hbj' := hbk.trans (show k ≤ j.castSucc by grind)
        have hAfterPrev : p ∈ liveValues (H.after j.castSucc) := by
          rcases hEnd with hBefore | hAfter
          · exact H.edge_live_predecessor hH hd b j hbj' hp hBefore
          · exact H.edge_live_predecessor hH hd b j hbj' hp (H.ghost_live_predecessor hH hd b j hbj' hp hAfter)
        grind

section
variable (g : P.BigGroup) (p : P.Prime g.val)

section
variable (hL : (H.liveVisits g p).Nonempty)

theorem live_before_between
    (i)
    (hb : (H.liveVisits g p).min' hL ≤ i)
    (hi : i ≤ (H.liveVisits g p).max' hL)
    (hstrict : (H.liveVisits g p).min' hL < i) :
    p.val ∈ liveValues (H.before i) := by
  let b := (H.liveVisits g p).min' hL
  let s := (H.liveVisits g p).max' hL
  have hpref := H.birthPrefixAfter_at_first hH g p hL
  rcases H.live_interval_global hH hd p s b (by omega) hpref (H.liveVisits_mem (Finset.max'_mem (H.liveVisits g p) hL)) i (by omega)
        (by omega) with hBefore | hAfter
  · exact hBefore
  · exact H.ghost_live_predecessor_lt hH hd b i (by omega) hpref hAfter

theorem live_after_before_stop
    (i : Fin n)
    (hb : (H.liveVisits g p).min' hL ≤ i.castSucc)
    (hi : i.castSucc < (H.liveVisits g p).max' hL) :
    p.val ∈ liveValues (H.after i.castSucc) := by
  let b := (H.liveVisits g p).min' hL
  let s := (H.liveVisits g p).max' hL
  have hpref := H.birthPrefixAfter_at_first hH g p hL
  have hnext : i.succ ≤ s := by
    grind
  rcases H.live_interval_global hH hd p s b (by omega) hpref (H.liveVisits_mem (Finset.max'_mem (H.liveVisits g p) hL)) i.succ
        (by grind) (by omega) with hBefore | hAfter
  · exact H.edge_live_predecessor hH hd b i (by omega) hpref hBefore
  · exact H.edge_live_predecessor hH hd b i (by omega) hpref (H.ghost_live_predecessor hH hd b i (by omega) hpref hAfter)

end

section
variable (i : Fin (n + 1))

theorem pendingBefore_iff_memory :
    H.toResiduePath.pendingBefore g p (H.lifeAssignment g p) i ↔
      p ∈ pendingPrimes ((H.before i).2.2 g) := by
  by_cases hL : (H.liveVisits g p).Nonempty
  · let birth := (H.liveVisits g p).min' hL
    let stop := (H.liveVisits g p).max' hL
    rw [show H.lifeAssignment g p = some (birth, stop) by simp [lifeAssignment, lifeSpan, birth, stop, hL]]
    simp only [ResiduePath.pendingBefore]
    constructor
    · rintro ⟨hbi, his, hnot⟩
      have hAct : p ∉ activePrimes (H.before i).2.1 g.val := by
        intro ha
        exact hnot ((H.activePrime_iff_visit i g p).mp ha)
      rcases Multiset.mem_add.mp (liveValues_mem_groupLive (H.before i) g p (H.live_before_between hH hd g p hL i hbi.le his hbi)) with ha | hpending
      · grind
      · exact hpending
    · intro hpending
      have hiLive : i ∈ H.liveVisits g p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl (groupLive_mem_liveValues (H.before i) g (show p ∈ groupLivePrimes (H.before i) g by
                unfold groupLivePrimes
                grind))⟩
      have hbi : birth ≤ i := Finset.min'_le _ _ hiLive
      have his : i ≤ stop := Finset.le_max' _ _ hiLive
      have hstrict : birth < i := by
        by_contra hn
        have hnone := H.no_pendingBefore_min hH hd g p hL
        grind
      have hnot : i ∉ H.toResiduePath.activeVisits g p := by
        intro hv
        have ha := (H.activePrime_iff_visit i g p).mpr hv
        exact (Multiset.disjoint_left.mp (big_live_structure (H.before i) (H.liveValues_nodup_of_distinct hH hd i).1 g).2.2) ha hpending
      grind
  · rw [show H.lifeAssignment g p = none by simp [lifeAssignment, lifeSpan, hL]]
    simp only [ResiduePath.pendingBefore]
    constructor
    · simp
    · intro hpending
      have hiLive : i ∈ H.liveVisits g p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl (groupLive_mem_liveValues _ g (show p ∈ groupLivePrimes (H.before i) g by
                unfold groupLivePrimes
                grind))⟩
      grind

theorem pendingAfter_iff_memory :
    H.toResiduePath.pendingAfter g p (H.lifeAssignment g p) i ↔
      p ∈ pendingPrimes ((H.after i).2.2 g) := by
  by_cases hL : (H.liveVisits g p).Nonempty
  · let birth := (H.liveVisits g p).min' hL
    let stop := (H.liveVisits g p).max' hL
    rw [show H.lifeAssignment g p = some (birth, stop) by simp [lifeAssignment, lifeSpan, birth, stop, hL]]
    simp only [ResiduePath.pendingAfter]
    constructor
    · rintro ⟨hbi, his, hnot⟩
      have hilt : i.val < n := by
        omega
      let e : Fin n := ⟨i.val, hilt⟩
      have he : e.castSucc = i := Fin.ext rfl
      have hAfter := H.live_after_before_stop hH hd g p hL e
        (by omega) (by omega)
      have hActAfter : p ∉ activePrimes (H.after i).2.1 g.val := by
        intro ha
        have heq := (hH.2.2.1 i).2.1
        have hb : p ∈ activePrimes (H.before i).2.1 g.val := by
          grind
        exact hnot ((H.activePrime_iff_visit i g p).mp hb)
      rcases Multiset.mem_add.mp (liveValues_mem_groupLive (H.after i) g p hAfter) with ha | hpending
      · grind
      · exact hpending
    · intro hpending
      have hiLive : i ∈ H.liveVisits g p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr (groupLive_mem_liveValues (H.after i) g (by
            unfold groupLivePrimes
            grind))⟩
      have hbi : birth ≤ i := Finset.min'_le _ _ hiLive
      have his : i ≤ stop := Finset.le_max' _ _ hiLive
      have hstrict : i < stop := by
        by_contra hn
        have heq : i = stop := by omega
        have hnone := H.no_pendingAfter_max hH hd g p hL
        grind
      have hnd := H.liveValues_nodup_of_distinct hH hd i
      have hnot : i ∉ H.toResiduePath.activeVisits g p := by
        intro hv
        have hb := (H.activePrime_iff_visit i g p).mpr hv
        have heq := (hH.2.2.1 i).2.1
        rw [heq] at hb
        exact (Multiset.disjoint_left.mp (big_live_structure (H.after i) hnd.2 g).2.2) hb hpending
      grind
  · rw [show H.lifeAssignment g p = none by simp [lifeAssignment, lifeSpan, hL]]
    simp only [ResiduePath.pendingAfter]
    constructor
    · simp
    · intro hpending
      have hiLive : i ∈ H.liveVisits g p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr (groupLive_mem_liveValues (H.after i) g (show p ∈ groupLivePrimes (H.after i) g by
                unfold groupLivePrimes
                grind))⟩
      grind

end

end

end

end

section
variable (i : Fin (n + 1)) (g : P.BigGroup)

theorem memory_eq_anchor_map_before
    (hAnch : H.AnchorInvariant i (H.before i)) :
    (H.before i).2.2 g =
      (pendingPrimes ((H.before i).2.2 g)).map
        (fun p => (⟨p, (H.toResiduePath.offset i - H.anchorOffset p.val : ℤ)⟩ : P.Particle g.val)) := by
  let z := (H.before i).2.2 g
  calc
    z = _ :=
      (memoryEntry_enumeration z).symm
    _ = Finset.univ.val.map (fun k =>
        ⟨(memoryEntry z k).1,
          (H.toResiduePath.offset i - H.anchorOffset (memoryEntry z k).1.val : ℤ)⟩) := by
          apply Multiset.map_congr rfl
          intro k hk
          have he := hAnch.2 g (memoryEntry z k) (_root_.Erdos821.S2Core.memoryEntry_mem z k)
          grind
    _ = _ := by
      rw [_root_.Erdos821.S2Core.pendingPrimes_enumeration z, Multiset.map_map]
      rfl

theorem memory_eq_anchor_map_after
    (hAnch : H.AnchorInvariant i (H.after i)) :
    (H.after i).2.2 g =
      (pendingPrimes ((H.after i).2.2 g)).map
        (fun p => (⟨p, (H.toResiduePath.offset i - H.anchorOffset p.val : ℤ)⟩ : P.Particle g.val)) := by
  let z := (H.after i).2.2 g
  calc
    z = _ :=
      (memoryEntry_enumeration z).symm
    _ = Finset.univ.val.map (fun k =>
        ⟨(memoryEntry z k).1,
          (H.toResiduePath.offset i - H.anchorOffset (memoryEntry z k).1.val : ℤ)⟩) := by
          apply Multiset.map_congr rfl
          intro k hk
          have he := hAnch.2 g (memoryEntry z k) (_root_.Erdos821.S2Core.memoryEntry_mem z k)
          grind
    _ = _ := by
      rw [_root_.Erdos821.S2Core.pendingPrimes_enumeration z, Multiset.map_map]
      rfl

end

variable (hH : H.Valid) (hd : H.DistinctBirths)
include hH hd

section
variable (g : P.BigGroup) (i : Fin (n + 1))

theorem pendingBeforePrimes_val_eq :
    (H.toResiduePath.pendingBeforePrimes H.lifeAssignment i g).val =
      pendingPrimes ((H.before i).2.2 g) := by
  rw [show H.toResiduePath.pendingBeforePrimes H.lifeAssignment i g = (pendingPrimes ((H.before i).2.2 g)).toFinset by
      ext p
      simp only [ResiduePath.pendingBeforePrimes, Finset.mem_filter, Finset.mem_univ,
        true_and, Multiset.mem_toFinset]
      exact H.pendingBefore_iff_memory hH hd g p i, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr ((big_live_structure (H.before i) (H.liveValues_nodup_of_distinct hH hd i).1 g).2.1)]

theorem pendingAfterPrimes_val_eq :
    (H.toResiduePath.pendingAfterPrimes H.lifeAssignment i g).val =
      pendingPrimes ((H.after i).2.2 g) := by
  rw [show H.toResiduePath.pendingAfterPrimes H.lifeAssignment i g = (pendingPrimes ((H.after i).2.2 g)).toFinset by
      ext p
      simp only [ResiduePath.pendingAfterPrimes, Finset.mem_filter, Finset.mem_univ,
        true_and, Multiset.mem_toFinset]
      exact H.pendingAfter_iff_memory hH hd g p i, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr ((big_live_structure (H.after i) (H.liveValues_nodup_of_distinct hH hd i).2 g).2.1)]

end

variable (hAnchor : HistoryAnchorTask) (i : Fin (n + 1)) (g : P.BigGroup)
include hAnchor

theorem memoryBefore_lifecycle_eq :
    H.toResiduePath.memoryBefore H.lifeAssignment i g = (H.before i).2.2 g := by
  let hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i) :=
    hAnchor F P J m n A H hH hd
  calc
    _ =
        _ :=
      H.toResiduePath.memoryBefore_eq_map H.lifeAssignment i g
    _ = _ := by
      rw [H.pendingBeforePrimes_val_eq hH hd g i]
    _ = _ := by
      apply Multiset.map_congr rfl
      intro p hp
      have hBefore := (H.pendingBefore_iff_memory hH hd g p i).2 hp
      have hnon : (H.liveVisits g p).Nonempty := by
        by_contra hnon
        simp [show H.lifeAssignment g p = none by simp [lifeAssignment, lifeSpan, hnon], ResiduePath.pendingBefore] at hBefore
      have hBirth := H.firstOffset_eq_anchor hH hd hAnch g p hnon
      have hRes :
          H.toResiduePath.offset i - H.toResiduePath.spanAnchor (H.lifeAssignment g p) =
            (H.toResiduePath.offset i - H.anchorOffset p.val : ZMod p.val) := by
        simpa [ResiduePath.spanAnchor, show H.lifeAssignment g p = some ((H.liveVisits g p).min' hnon, (H.liveVisits g p).max' hnon) by simp [lifeAssignment, lifeSpan, hnon]] using by grind
      grind
    _ = _ := (H.memory_eq_anchor_map_before i g (hAnch i).1).symm

theorem memoryAfter_lifecycle_eq :
    H.toResiduePath.memoryAfter H.lifeAssignment i g = (H.after i).2.2 g := by
  let hAnch : ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i) :=
    hAnchor F P J m n A H hH hd
  calc
    _ =
        _ :=
      H.toResiduePath.memoryAfter_eq_map H.lifeAssignment i g
    _ = _ := by
      rw [H.pendingAfterPrimes_val_eq hH hd g i]
    _ = _ := by
      apply Multiset.map_congr rfl
      intro p hp
      have hAfter := (H.pendingAfter_iff_memory hH hd g p i).2 hp
      have hnon : (H.liveVisits g p).Nonempty := by
        by_contra hnon
        simp [show H.lifeAssignment g p = none by simp [lifeAssignment, lifeSpan, hnon], ResiduePath.pendingAfter] at hAfter
      have hBirth := H.firstOffset_eq_anchor hH hd hAnch g p hnon
      have hRes :
          H.toResiduePath.offset i - H.toResiduePath.spanAnchor (H.lifeAssignment g p) =
            (H.toResiduePath.offset i - H.anchorOffset p.val : ZMod p.val) := by
        simpa [ResiduePath.spanAnchor, show H.lifeAssignment g p = some ((H.liveVisits g p).min' hnon, (H.liveVisits g p).max' hnon) by simp [lifeAssignment, lifeSpan, hnon]] using by grind
      grind
    _ = _ := (H.memory_eq_anchor_map_after i g (hAnch i).2).symm
