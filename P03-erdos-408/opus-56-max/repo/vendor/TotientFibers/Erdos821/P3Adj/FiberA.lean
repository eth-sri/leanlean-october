module

public import Erdos821.P3Adj.Factor
public import Erdos821.P3Adj.Basic
public import Erdos821.P3Adj.Weight

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Adj

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {P : PrimeGroups} {g : P.BigGroup} (s u : P.Memory g.val)

def isZeroParticle (v : P.Particle g.val)  := v.2 = 0

instance : DecidablePred (isZeroParticle (P := P) (g := g)) := fun v =>
  inferInstanceAs (Decidable (v.2 = 0))

section
variable (s : P.Memory g.val) (v : P.Particle g.val)

def Sv  :=
  Finset.univ.filter (fun i => memoryEntry s i = v)

lemma Sv_card :
    (Sv (P := P) (g := g) s v).card = s.count v := by
  unfold Sv
  exact (count_eq_card_filter s v).symm

lemma Sv_disjoint (w) (hvw : v ≠ w) :
    Disjoint (Sv (P := P) (g := g) s v) (Sv (P := P) (g := g) s w) := by
  unfold Sv
  apply Finset.disjoint_filter.mpr
  grind

end

lemma delete_count_Sv (A) (v) :
    (deleteMemoryIndices s A).count v = (Sv (P := P) (g := g) s v \ A).card := by
  rw [show (deleteMemoryIndices s A).count v = ((Finset.univ \ A).filter (fun i => memoryEntry s i = v)).card by
      unfold deleteMemoryIndices
      rw [show (Finset.univ \ A).toList.map (memoryEntry s) = ((Finset.univ \ A).val).map (memoryEntry s) by rw [← Finset.coe_toList, Multiset.map_coe], Multiset.count_map, show ((Finset.univ \ A).val).filter (fun a => v = memoryEntry s a) = ((Finset.univ \ A).val).filter (fun a => memoryEntry s a = v) by
          apply Multiset.filter_congr
          grind]
      have h2 : (((Finset.univ \ A).val).filter (fun i => memoryEntry s i = v)).card
          = ((Finset.univ \ A).filter (fun i => memoryEntry s i = v)).card := by
        rw [← Finset.filter_val]
        rfl
      omega, show (Finset.univ \ A).filter (fun i => memoryEntry s i = v) = Sv (P := P) (g := g) s v \ A by
      unfold Sv
      grind]

/-- Every index lies in its own value block. -/
lemma mem_Sv_self (i) :
    i ∈ Sv (P := P) (g := g) s (memoryEntry s i) := by
  unfold Sv
  simp

/-- Any deleted set splits across value blocks. -/
lemma A_eq_biUnion (A) :
    A = Finset.univ.biUnion (fun v => Sv (P := P) (g := g) s v ∩ A) := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    exact ⟨memoryEntry s i, mem_Sv_self s i, hi⟩
  grind

section
variable (v : P.Particle g.val)

/-- Zero blocks lie inside zero indices; nonzero blocks are disjoint from them. -/
lemma Sv_subset_zero (hv : isZeroParticle (P := P) (g := g) v) :
    Sv (P := P) (g := g) s v ⊆ zeroMemoryIndices s := by
  unfold Sv zeroMemoryIndices isZeroParticle at *
  grind

lemma Sv_disjoint_zero (hv : ¬ isZeroParticle (P := P) (g := g) v) :
    Disjoint (Sv (P := P) (g := g) s v) (zeroMemoryIndices s) := by
  unfold Sv zeroMemoryIndices isZeroParticle at *
  apply Finset.disjoint_filter.mpr
  grind

end

/-- Deletion fiber: deleted index sets giving surviving `u`. -/
def fiberA  :=
  Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s ∧ deleteMemoryIndices s A = u)

/-- Nonzero preservation needed for nonempty fiber. -/
def nonzeroPreserved  :=
  ∀ v, ¬ isZeroParticle v → u.count v = s.count v

section
variable (A : Finset (Fin s.card))

/-- Fiber implies prescribed intersection sizes. -/
lemma fiber_imp_inter_card
    (hA : A ∈ fiberA (P := P) (g := g) s u) (v) :
    (Sv (P := P) (g := g) s v ∩ A).card = s.count v - u.count v := by
  have hmem : A ⊆ zeroMemoryIndices s ∧ deleteMemoryIndices s A = u := by
    simpa only [fiberA, Finset.mem_filter, Finset.mem_univ, true_and] using hA
  grind [delete_count_Sv, Sv_card]

/-- Deletion is always a submultiset. -/
lemma delete_le : deleteMemoryIndices s A ≤ s := by
  rw [Multiset.le_iff_count]
  grind [delete_count_Sv, Sv_card]

/-- Fiber implies validity (nonzero preserved and submultiset). -/
lemma fiber_imp_valid (hA : A ∈ fiberA (P := P) (g := g) s u) :
    nonzeroPreserved (P := P) (g := g) s u ∧ u ≤ s := by
  have hmem : A ⊆ zeroMemoryIndices s ∧ deleteMemoryIndices s A = u := by
    simpa only [fiberA, Finset.mem_filter, Finset.mem_univ, true_and] using hA
  constructor
  · intro v hv
    have hdisj := Sv_disjoint_zero   s v hv
    have hinter : Sv (P := P) (g := g) s v ∩ A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      rw [Finset.mem_inter] at hi
      exact (show i ∉ zeroMemoryIndices s by
          have hdisj' := hdisj
          rw [Finset.disjoint_left] at hdisj'
          exact hdisj' hi.1) (hmem.1 hi.2)
    have hinter_size := fiber_imp_inter_card   s u A hA v
    rw [show (Sv (P := P) (g := g) s v ∩ A).card = 0 by grind] at hinter_size
    have hle : u.count v ≤ s.count v := by
      have hle' : (deleteMemoryIndices s A).count v ≤ s.count v := by
        have hle'' := delete_le   s A
        gcongr
      grind
    omega
  · rw [← hmem.2]
    exact delete_le s A

end

lemma fiberA_card :
    (fiberA (P := P) (g := g) s u).card =
    if nonzeroPreserved (P := P) (g := g) s u ∧ u ≤ s then
      ∏ v : P.Particle g.val, Nat.choose (s.count v) (u.count v)
    else 0 := by
  by_cases hvalid : nonzeroPreserved (P := P) (g := g) s u ∧ u ≤ s
  · rw [ite_eq_left hvalid]
    obtain ⟨hpres, hle⟩ := hvalid
    have hcount_le : ∀ v : P.Particle g.val, u.count v ≤ s.count v := by
      rwa [← Multiset.le_iff_count]
    let k : P.Particle g.val → ℕ := fun v => s.count v - u.count v
    let t : ∀ v : P.Particle g.val, Finset (Finset (Fin s.card)) :=
      fun v => Finset.powersetCard (k v) (Sv (P := P) (g := g) s v)
    let Pf : Finset (∀ v : P.Particle g.val, Finset (Fin s.card)) :=
      Fintype.piFinset t
    -- Forward map lands in piFinset
    rw [Finset.card_bij (fun A _ => (fun v => Sv (P := P) (g := g) s v ∩ A))
          (by grind [fiber_imp_inter_card]) (by
              intro A1 _ A2 _ heq
              have h1 := A_eq_biUnion   s A1
              have h2 := A_eq_biUnion   s A2
              grind) (show ∀ D ∈ Pf, ∃ A, ∃ (_ : A ∈ fiberA (P := P) (g := g) s u), (fun v => Sv (P := P) (g := g) s v ∩ A) = D by
                  intro D hD
                  have hDmem : ∀ v, D v ⊆ Sv (P := P) (g := g) s v ∧ (D v).card = k v := by
                    grind
                  let A0 : Finset (Fin s.card) := Finset.univ.biUnion D
                  have hA0_mem : A0 ∈ fiberA (P := P) (g := g) s u := by
                    have hA0_sub : A0 ⊆ zeroMemoryIndices s := by
                      unfold A0
                      apply Finset.biUnion_subset.mpr
                      intro v _
                      by_cases hvz : isZeroParticle (P := P) (g := g) v
                      · grind [Sv_subset_zero]
                      · have hk0 : k v = 0 := by
                          simp only [k]
                          have hpresv := hpres v hvz
                          omega
                        have hcard0 : (D v).card = 0 := by
                          have hcard := (hDmem v).2
                          omega
                        grind
                    have hA0_del : deleteMemoryIndices s A0 = u := by
                      apply Multiset.ext.mpr
                      intro v
                      rw [delete_count_Sv s A0 v]
                      rw [show (Sv (P := P) (g := g) s v \ A0).card = (Sv (P := P) (g := g) s v).card - (Sv (P := P) (g := g) s v ∩ A0).card by grind, show Sv (P := P) (g := g) s v ∩ A0 = D v by
                          apply Finset.ext
                          intro x
                          simp only [Finset.mem_inter]
                          constructor
                          · rintro ⟨hxS, hxU⟩
                            rw [Finset.mem_biUnion] at hxU
                            obtain ⟨w, _, hxDw⟩ := hxU
                            have hxSw : x ∈ Sv (P := P) (g := g) s w := by grind
                            by_cases hvw : v = w
                            · grind
                            · have hdisj := Sv_disjoint   s v w hvw
                              exact False.elim (by
                                  rw [Finset.disjoint_left] at hdisj
                                  grind)
                          grind, (hDmem v).2, Sv_card s v]
                      simp only [k]
                      have hle_v := hcount_le v
                      omega
                    simp only [fiberA, Finset.mem_filter, Finset.mem_univ, true_and]
                    grind
                  have hA0_eq : (fun v => Sv (P := P) (g := g) s v ∩ A0) = D := by
                    apply funext
                    intro v
                    apply Finset.ext
                    intro x
                    simp only [Finset.mem_inter]
                    constructor
                    · rintro ⟨hxS, hxU⟩
                      rw [Finset.mem_biUnion] at hxU
                      obtain ⟨w, _, hxDw⟩ := hxU
                      have hxSw : x ∈ Sv (P := P) (g := g) s w := by grind
                      by_cases hvw : v = w
                      · grind
                      · have hdisj := Sv_disjoint   s v w hvw
                        exact False.elim (by
                            rw [Finset.disjoint_left] at hdisj
                            grind)
                    grind
                  grind)]
    simp only [Pf, t, k, Fintype.card_piFinset, Finset.card_powersetCard, Sv_card]
    apply Finset.prod_congr rfl
    intro v _
    rw [Nat.choose_symm (hcount_le v)]
  · rw [ite_eq_right hvalid]
    apply Finset.card_eq_zero.mpr
    grind [fiber_imp_valid]
