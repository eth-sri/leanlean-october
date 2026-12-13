module

public import Erdos821.P3Live.Conservation

/-! Live prime multiplicities are bounded by the original performed births. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem multiset_map_sum {α β ι : Type*} (s : Finset ι) (f : ι → Multiset α) (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, Multiset.map_add]

section
variable {M : ℕ}

theorem activePrimes_act (π : P.Permutations M) (a : P.Labels M) (g : P.Group) :
    activePrimes (P.act π a) g = activePrimes a g := Equiv.sum_comp (π g) fun i => ({a g i} : Multiset (P.Prime g))

def groupLivePrimes (s : P.MemoryState M) (g : P.BigGroup) : Multiset <| P.Prime g.val :=
  activePrimes s.2.1 g.val + pendingPrimes (s.2.2 g)

def liveValues (s : P.MemoryState M) : Multiset ℕ :=
  ∑ g : P.BigGroup, (groupLivePrimes s g).map Subtype.val

def ghostNewValues {s t : P.MemoryState M} (c : GhostChoice s t) : Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ h : Fin (c.2.1 g).val, {(c.2.2 g h).val}

end

def edgeNewValues {J ell m : ℕ} (ν : Pattern P J ell m) (a : P.Labels <| J + ell)
    (prom : P.BigGroup → Finset (Fin <| J + ell)) : Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ h ∈ unsharedDroppedSlots ν g.val <| prom g, {(a g.val h).val}

theorem liveValues_permActive {M : ℕ} (π : P.Permutations M) (s : P.MemoryState M) :
    liveValues (Erdos821.S2Core.permuteActive π s) = liveValues s := by
  simp only [liveValues, groupLivePrimes, Erdos821.S2Core.permuteActive, activePrimes_act]

theorem ghost_liveValues_le {M : ℕ} {s t : P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) (ha : s.2.1 = t.2.1) :
    liveValues t ≤ liveValues s + ghostNewValues c := by
  have hg (g : P.BigGroup) : groupLivePrimes t g ≤ groupLivePrimes s g +
      ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val)) := by
    have hp : pendingPrimes (t.2.2 g) ≤ pendingPrimes (s.2.2 g) +
        ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val)) := by
      rw [← ghost_live_conservation c hc g]
      exact Multiset.le_add_right _ _
    dsimp only [groupLivePrimes]
    rw [← ha]
    exact le_of_le_of_eq (add_le_add (le_refl _) hp) <| by ac_rfl
  simp only [liveValues, ghostNewValues, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  simpa only [Multiset.map_add, multiset_map_sum, Multiset.map_singleton] using (Multiset.map_le_map (f := Subtype.val) <| hg g)

theorem edge_liveValues_le (hTask : EdgeLiveConservationTask) (A : Model F P J m)
    (ν : Pattern P J F.ell m) (forward : Bool) (u : P.Aux J)
    (s t : P.MemoryState <| J + F.ell) (c : TransferChoice s) (hc : rawEdgeValid A ν forward u s t c) :
    liveValues t ≤ liveValues s + edgeNewValues ν t.2.1 c.2.1 := by
  simp only [liveValues, edgeNewValues, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  have hp : groupLivePrimes t g ≤ groupLivePrimes s g +
      slotPrimes (t.2.1 g.val) (unsharedDroppedSlots ν g.val <| c.2.1 g) := le_of_le_of_eq (Multiset.le_add_right _ _)
      <| hTask F P J m A ν forward u s t c hc g
  simpa only [Multiset.map_add, slotPrimes, multiset_map_sum, Multiset.map_singleton] using (Multiset.map_le_map (f := Subtype.val) hp)

namespace MemoryHistory
variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

theorem ghost_liveValues_le (hH : H.Valid) (i : Fin <| n + 1) :
    liveValues (H.after i) ≤ liveValues (H.before i) + H.ghostBirthValues i :=
  Erdos821.S2Core.ghost_liveValues_le (H.ghost i) (hH.2.2.1 i).2.2 (hH.2.2.1 i).2.1

theorem edge_liveValues_le (hTask : EdgeLiveConservationTask) (hH : H.Valid) (i : Fin n) :
    liveValues (H.before i.succ) ≤ liveValues (H.after i.castSucc) + H.freshBirthValues i := by
  have he := Erdos821.S2Core.edge_liveValues_le hTask A (A.pattern (H.edge i).2.2.1)
    (edgeForward i) (H.edge i).2.2.2.1 (Erdos821.S2Core.permuteActive (H.edge i).1 <| H.after i.castSucc)
    (Erdos821.S2Core.permuteActive (H.edge i).2.1 <| H.before i.succ) (H.edge i).2.2.2.2 (hH.2.2.2 i).1
  rw [liveValues_permActive, liveValues_permActive] at he
  exact he

end MemoryHistory

end

/-! A chronological multiset bound: stores and promotions do not create births. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem sum_fin_through {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Fin n → R) (i : Fin n) :
    (∑ j : Fin n, if j.val ≤ i.val then f j else 0) =
      (∑ j : Fin n, if j.val < i.val then f j else 0) + f i := by
  trans ∑ j : Fin n, ((if j.val < i.val then f j else 0) + (if j = i then f i else 0))
  · grind
  · simp [Finset.sum_add_distrib]

theorem finite_multiset_growth (n : ℕ) (initial : Multiset ℕ)
    (before after ghost : Fin (n + 1) → Multiset ℕ) (fresh : Fin n → Multiset ℕ)
    (hzero : before 0 = initial)
    (hghost : ∀ i, after i ≤ before i + ghost i)
    (hedge : ∀ i : Fin n, before i.succ ≤ after i.castSucc + fresh i) :
    ∀ i, before i ≤ initial + (∑ j, if j.val < i.val then ghost j else 0) +
        (∑ e : Fin n, if e.val < i.val then fresh e else 0) ∧
      after i ≤ initial + (∑ j, if j.val ≤ i.val then ghost j else 0) +
        (∑ e : Fin n, if e.val < i.val then fresh e else 0) := by
  have hG (i : Fin n) : (∑ j : Fin (n + 1), if j.val < i.succ.val then ghost j else 0) =
      ∑ j : Fin (n + 1), if j.val ≤ i.castSucc.val then ghost j else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
  have hE (i : Fin n) : (∑ e : Fin n, if e.val < i.succ.val then fresh e else 0) =
      (∑ e : Fin n, if e.val < i.castSucc.val then fresh e else 0) + fresh i := by
    simpa only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff] using sum_fin_through n fresh i
  intro i
  induction i using Fin.induction with
  | zero =>
      constructor
      · simp [hzero]
      · simpa [hzero] using hghost 0
  | succ i ih =>
      have hb : before i.succ ≤ initial + (∑ j : Fin (n + 1), if j.val < i.succ.val then ghost j else 0) +
          (∑ e : Fin n, if e.val < i.succ.val then fresh e else 0) := le_trans (hedge i) <| le_of_le_of_eq (add_le_add ih.2 <| le_refl _) <| by rw [hG, hE]; ac_rfl
      constructor
      · exact hb
      · exact le_trans (hghost i.succ) <| le_of_le_of_eq (add_le_add hb <| le_refl _) <| by rw [sum_fin_through]; ac_rfl

section
variable {M : ℕ} (s : P.MemoryState M) (hs : liveValues s |>.Nodup) (g : P.BigGroup)
include hs

theorem groupLivePrimes_nodup : groupLivePrimes s g |>.Nodup := by
  exact Multiset.Nodup.of_map Subtype.val <| Multiset.nodup_of_le (by
    unfold liveValues
    exact Finset.single_le_sum (f := fun h => groupLivePrimes s h |>.map Subtype.val)
      (fun _ _ => zero_le) <| Finset.mem_univ g) hs

theorem big_live_structure :
    Function.Injective (s.2.1 g.val) ∧ (pendingPrimes <| s.2.2 g).Nodup ∧
      Disjoint (activePrimes s.2.1 g.val) (pendingPrimes <| s.2.2 g) := by
  have hg := Multiset.nodup_add.mp <| groupLivePrimes_nodup s hs g
  refine ⟨?_, hg.2⟩
  have ha : (Finset.univ : Finset (Fin M)).val.map (s.2.1 g.val) |>.Nodup := by
    rw [← sum_singletons_eq_map]
    exact hg.1
  intro i j he
  exact Multiset.inj_on_of_nodup_map ha i (Finset.mem_univ i) j (Finset.mem_univ j) he

end

namespace MemoryHistory
variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

theorem initial_liveValues (hH : H.Valid) : liveValues (H.before 0) = H.initialBirthValues := by
  simp only [liveValues, groupLivePrimes, hH.1, pendingPrimes, Multiset.map_zero, add_zero,
    activePrimes, multiset_map_sum, Multiset.map_singleton, initialBirthValues]

section
variable (hTask : EdgeLiveConservationTask) (hH : H.Valid)
include hTask hH

theorem liveValues_le_births (i : Fin <| n + 1) :
    liveValues (H.before i) ≤ H.birthValues ∧ liveValues (H.after i) ≤ H.birthValues := by
  have he := finite_multiset_growth n H.initialBirthValues
    (fun i => liveValues <| H.before i) (fun i => liveValues <| H.after i)
    H.ghostBirthValues H.freshBirthValues (H.initial_liveValues hH)
    (H.ghost_liveValues_le hH) (H.edge_liveValues_le hTask hH) i
  have hg₁ : (∑ j : Fin (n + 1), if j.val < i.val then H.ghostBirthValues j else 0) ≤
      ∑ j, H.ghostBirthValues j := by
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> simp
  have hg₂ : (∑ j : Fin (n + 1), if j.val ≤ i.val then H.ghostBirthValues j else 0) ≤
      ∑ j, H.ghostBirthValues j := by
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> simp
  have hf : (∑ e : Fin n, if e.val < i.val then H.freshBirthValues e else 0) ≤
      ∑ e, H.freshBirthValues e := by
    apply Finset.sum_le_sum
    intro e _
    split_ifs <;> simp
  exact ⟨he.1.trans <| add_le_add (add_le_add (le_refl _) hg₁) hf,
    he.2.trans <| add_le_add (add_le_add (le_refl _) hg₂) hf⟩

variable (hd : H.DistinctBirths) (i : Fin <| n + 1)
include hd

theorem liveValues_nodup : (liveValues <| H.before i).Nodup ∧ (liveValues <| H.after i).Nodup :=
  ⟨Multiset.nodup_of_le (H.liveValues_le_births hTask hH i).1 hd,
    Multiset.nodup_of_le (H.liveValues_le_births hTask hH i).2 hd⟩

theorem big_active_injective (g : P.BigGroup) :
    Function.Injective (H.before i |>.2.1 g.val) ∧ Function.Injective (H.after i |>.2.1 g.val) :=
  ⟨big_live_structure (H.before i) (H.liveValues_nodup hTask hH hd i).1 g |>.1,
    big_live_structure (H.after i) (H.liveValues_nodup hTask hH hd i).2 g |>.1⟩

end

theorem liveValues_nodup_of_distinct (hH : H.Valid) (hd : H.DistinctBirths) (i : Fin <| n + 1) :
    (liveValues <| H.before i).Nodup ∧ (liveValues <| H.after i).Nodup :=
  H.liveValues_nodup EdgeLiveConservationTask_proof hH hd i

end MemoryHistory

end

/-! Forgetting a distinct memory history gives a compatible physical label path. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem smallPhysical_act_iff {M : ℕ} (y : P.SmallResidues) (π : P.Permutations M) (a : P.Labels M) :
    P.smallPhysical y (P.act π a) ↔ P.smallPhysical y a := by
  constructor
  · intro hs g
    constructor
    · intro i j he
      exact π g.val |>.symm.injective <| hs g |>.1 <| by
        simpa only [PrimeGroups.act, Equiv.apply_symm_apply] using he
    · intro i
      exact Eq.mp (congrArg (y g · = 0) <| by
        simp [PrimeGroups.act])
        <| hs g |>.2 <| π g.val |>.symm i
  · intro hs g
    exact ⟨hs g |>.1.comp (π g.val).injective, fun i => hs g |>.2 <| π g.val i⟩

theorem translateSmallResidues_zero (y : P.SmallResidues) : translateSmallResidues 0 y = y := by
  funext g p
  simp [translateSmallResidues]

theorem translateSmallResidues_add (delta epsilon : ℤ) (y : P.SmallResidues) :
    translateSmallResidues (delta + epsilon) y =
      translateSmallResidues epsilon (translateSmallResidues delta y) := by
  funext g p
  simp only [translateSmallResidues, Int.cast_add, add_assoc]

theorem residuePath_offset_succ {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n) (i : Fin n) :
    Q.offset i.succ = Q.offset i.castSucc + Q.step i := by
  simpa only [ResiduePath.offset, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff] using
    sum_fin_through n Q.step i

namespace MemoryHistory
variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

def toResiduePath : ResiduePath A n where
  labels := fun i => H.before i |>.2.1
  sourcePerm := fun i => H.edge i |>.1
  targetPerm := fun i => H.edge i |>.2.1
  pattern := fun i => H.edge i |>.2.2.1
  free := fun i => H.edge i |>.2.2.2.1

theorem smallPhysical_before (hn : 0 < n) (hH : H.Valid) (i : Fin <| n + 1) :
    P.smallPhysical (H.before i).1 (H.before i).2.1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · let e : Fin n := ⟨0, hn⟩
    have hp :=
      smallPhysical_act_iff (H.after 0).1 (H.edge e).1 (H.after 0).2.1 |>.mp (hH.2.2.2 e).1.1
    rw [hH.2.2.1 0 |>.1, hH.2.2.1 0 |>.2.1]
    exact hp
  · exact smallPhysical_act_iff (H.before j.succ).1 (H.edge j).2.1 (H.before j.succ).2.1 |>.mp (hH.2.2.2 j).1.2.1

theorem toResiduePath_valid (hTask : EdgeLiveConservationTask) (hn : 0 < n)
    (hH : H.Valid) (hd : H.DistinctBirths) : H.toResiduePath.Valid := by
  constructor
  · intro i g
    by_cases hg : P.big g = true
    · exact H.big_active_injective hTask hH hd i ⟨g, hg⟩ |>.1
    · exact H.smallPhysical_before hn hH i ⟨g, by cases he : P.big g <;> simp_all⟩ |>.1
  · intro i
    dsimp only [toResiduePath, ResiduePath.source, ResiduePath.target]
    rw [hH.2.2.1 i.castSucc |>.2.1]
    exact ⟨hH.2.2.2 i |>.1.2.2.1, hH.2.2.2 i |>.1.2.2.2.1⟩

theorem toResiduePath_valid_of_distinct (hn : 0 < n) (hH : H.Valid) (hd : H.DistinctBirths) :
    H.toResiduePath.Valid := H.toResiduePath_valid EdgeLiveConservationTask_proof hn hH hd

theorem small_residue_step (hH : H.Valid) (i : Fin n) :
    (H.before i.succ).1 = translateSmallResidues (H.toResiduePath.step i) (H.before i.castSucc).1 := by
  have he := hH.2.2.2 i |>.1.2.2.2.2.1
  dsimp only [Erdos821.S2Core.permuteActive] at he
  rw [← hH.2.2.1 i.castSucc |>.1, ← hH.2.2.1 i.castSucc |>.2.1] at he
  exact he

theorem small_residue_translation (hH : H.Valid) (i : Fin <| n + 1) :
    (H.before i).1 = translateSmallResidues (H.toResiduePath.offset i) (H.before 0).1 := by
  induction i using Fin.induction with
  | zero => rw [ResiduePath.offset_zero, translateSmallResidues_zero]
  | succ i ih =>
      exact Eq.trans
        (Eq.trans (H.small_residue_step hH i) <| congrArg (translateSmallResidues <| H.toResiduePath.step i) ih)
        <| Eq.trans (translateSmallResidues_add _ _ _).symm <| by rw [residuePath_offset_succ]

end MemoryHistory

end

/-! Each distinct birth fixes one prime's congruence anchor for its entire lifespan. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace MemoryHistory
variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

def birthBound (_H : MemoryHistory A n) : ℕ := P.allPrimes.card + n * ((J + F.ell) * Fintype.card P.BigGroup)

def birthOffset : BirthAddress P (J + F.ell) n H.birthBound → ℤ
  | .inl _ => 0
  | .inr (.inl (i, _, _)) => H.toResiduePath.offset i.succ
  | .inr (.inr (i, _, _)) => H.toResiduePath.offset i

def anchorOffset (p : ℕ) : ℤ :=
  if h : ∃ a : BirthAddress P (J + F.ell) n H.birthBound,
      H.addressPerformed H.birthBound a ∧ H.addressValue H.birthBound a = p then
    H.birthOffset (Classical.choose h)
  else 0

section
variable (hH : H.Valid) (hd : H.DistinctBirths)
include hH hd

/-- Distinctness makes this choice independent of the witness. -/
theorem anchorOffset_eq_birth
    (a : BirthAddress P (J + F.ell) n H.birthBound) (p : ℕ)
    (ha : H.addressPerformed H.birthBound a) (hp : H.addressValue H.birthBound a = p) :
    H.anchorOffset p = H.birthOffset a := by
  have hx : ∃ a : BirthAddress P (J + F.ell) n H.birthBound,
      H.addressPerformed H.birthBound a ∧ H.addressValue H.birthBound a = p := ⟨a, ha, hp⟩
  rw [anchorOffset, dite_eq_left hx]
  have hs := Classical.choose_spec hx
  have hi := H.distinctBirths_iff_addresses H.birthBound (H.distinct_truncated hH hd) |>.mp hd
  exact congrArg H.birthOffset <| hi
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) <| hs.2.trans hp.symm

theorem anchorOffset_initial (g : P.BigGroup) (i : Fin <| J + F.ell) :
    H.anchorOffset (H.before 0 |>.2.1 g.val i).val = 0 :=
  H.anchorOffset_eq_birth hH hd (.inl (g, i)) _ True.intro rfl

end

/-- All big active and pending coordinates keep the same unique birth anchor. -/
def AnchorInvariant (i : Fin <| n + 1) (s : P.MemoryState <| J + F.ell) : Prop :=
  (∀ g : P.BigGroup, ∀ j : Fin <| J + F.ell,
    (H.toResiduePath.offset i : ZMod (s.2.1 g.val j).val) =
      (H.anchorOffset (s.2.1 g.val j).val : ZMod (s.2.1 g.val j).val)) ∧
  (∀ g : P.BigGroup, ∀ z ∈ s.2.2 g,
    z.2 = ((H.toResiduePath.offset i - H.anchorOffset z.1.val : ℤ) : ZMod z.1.val))

theorem anchorInvariant_initial (hH : H.Valid) (hd : H.DistinctBirths) : H.AnchorInvariant 0 <| H.before 0 := by
  constructor
  · intro g j
    rw [ResiduePath.offset_zero, H.anchorOffset_initial hH hd]
  · intro g z hz
    rw [hH.1 g] at hz
    have hz' : False := by simp at hz
    exact hz'.elim

end MemoryHistory

/-- Structural forward correctness of the residue anchors. No analytic bounds,
step-size asymptotics, or auxiliary label laws enter this task. -/
def HistoryAnchorTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (H : MemoryHistory A n), H.Valid → H.DistinctBirths →
      ∀ i, H.AnchorInvariant i (H.before i) ∧ H.AnchorInvariant i (H.after i)

end Erdos821.S2Core
