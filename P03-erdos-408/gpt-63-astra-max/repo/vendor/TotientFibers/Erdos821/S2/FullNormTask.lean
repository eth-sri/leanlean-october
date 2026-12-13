module

public import Erdos821.P3Adj.Adjoint
public import Erdos821.P3Rows.GhostRows
public import Erdos821.P3Tail.MemoryTail

/-! Restricting both endpoint states preserves a nonnegative weighted norm bound. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

theorem normBound_project {α : Type*} (mass : α → ℝ) (K : α → α → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hm : ∀ a, 0 ≤ mass a)
    (hK : NormBound mass K C) (keep : α → Prop) :
    NormBound mass (projectKernel keep K) C := by
  intro s t f g
  have he :
      (∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * projectKernel keep K a b * g b) =
        ∑ a ∈ s.filter keep, ∑ b ∈ t.filter keep,
          (mass a : ℂ) * star (f a) * K a b * g b := by
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : keep a
    · simp only [ha, ite_true]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : keep b <;> simp [projectKernel, ha, hb]
    · simp [projectKernel, ha]
  rw [he]
  have hs : (∑ a ∈ s.filter keep, mass a * ‖f a‖ ^ 2) ≤
      ∑ a ∈ s, mass a * ‖f a‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun a _ _ => mul_nonneg (hm a) <| sq_nonneg _
  exact le_trans
    (hK _ _ f g)
    <| le_trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hC) <| Real.sqrt_nonneg _)
      <| mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <| Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun b _ _ => mul_nonneg (hm b) <| sq_nonneg _) <| mul_nonneg hC <| Real.sqrt_nonneg _

end

/-! Nonnegative memory measures and the assembly of the two ghost estimates. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups}

section
variable (F : FixedData)

theorem tiltedMu_big_pos (n : ℕ) (hV : ∀ g, 0 < P.V g)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (g : P.BigGroup) (p : P.Prime g.val) : 0 < tiltedMu F P n g.val p := by
  exact inv_pos.mpr <| mul_pos (mul_pos (hV g.val) <| by exact_mod_cast P.prime g.val p.val p.property |>.pos) <| hb g p

theorem groupMemoryMass_nonneg (n : ℕ) (g : P.BigGroup)
    (hmu : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p) (z : P.Memory g.val) :
    0 ≤ P.groupMemoryMass F n g.val z := by
  unfold PrimeGroups.groupMemoryMass
  apply div_nonneg
  · apply Multiset.prod_nonneg
    intro x hx
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hmu u.1
  positivity

theorem memoryMass_nonneg (J n : ℕ) (hV : ∀ g, 0 < P.V g)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (s : P.MemoryState <| J + F.ell) : 0 ≤ P.memoryMass F J n s := by
  unfold PrimeGroups.memoryMass
  split_ifs
  · apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · positivity
        · exact Finset.prod_nonneg fun g _ => zpow_pos (hV g.val) _ |>.le
      · apply Finset.prod_nonneg
        intro g _
        exact Finset.prod_nonneg fun i _ => tiltedMu_big_pos F n hV hb g _ |>.le
    · apply Finset.prod_nonneg
      intro g _
      exact groupMemoryMass_nonneg F n g (fun p => tiltedMu_big_pos F n hV hb g p |>.le) _
  positivity

end

variable (hAdj : GhostAdjointTask) (hRows : GhostRowsTask) (F : FixedData) (J n : ℕ)
  (r : MemoryParameters F) (hV : ∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax)
  (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
  (hmu : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2) (i : Fin <| n + 1)
include hAdj hRows hV hb hmu

/-- Once the independent row and factorial-adjoint tasks are proved, all local
modulus-one multipliers retain the same ghost L² bound. -/
theorem scaled_ghost_domination_of_tasks (d : ℝ) (hd : d = 1 ∨ d = 2)
    (K : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℂ)
    (hbound : ∀ s t, ‖K s t‖ ≤ absoluteScaledMemoryGhostKernel F J n r.rho d i s t) :
    NormBound (P.memoryMass F J n) K
      <| (Real.exp <| 4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card := by
  let C := (Real.exp <| 4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card
  have hC : 0 ≤ C := (pow_pos (Real.exp_pos _) _).le
  have hm := memoryMass_nonneg F J n (fun g => (hV g).1) hb
  have hw (s : P.MemoryState <| J + F.ell) : 0 < P.memoryWeight r.v s :=
    pow_pos (lt_trans zero_lt_one r.v_gt) _
  have hdpos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have hr (s : P.MemoryState <| J + F.ell) := hRows F P J n r hV hb hmu d hd i s
  have hc (s t : P.MemoryState <| J + F.ell) :=
    hAdj F P J n r (fun g => (hV g).1) hb d hd i s t
  have hrow (s : P.MemoryState <| J + F.ell) (S : Finset <| P.MemoryState <| J + F.ell) :
      ∑ t ∈ S, ‖K s t‖ * P.memoryWeight r.v t ≤ C * P.memoryWeight r.v s := le_trans
      (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hbound s t) (hw t).le)
      <| le_trans
        ((hr s).1.sum_le_tsum S fun t _ => mul_nonneg ((norm_nonneg _).trans <| hbound s t) (hw t).le)
        (hr s).2.1
  have hcol (t : P.MemoryState <| J + F.ell) (S : Finset <| P.MemoryState <| J + F.ell) :
      ∑ s ∈ S, P.memoryMass F J n s * ‖K s t‖ * P.memoryWeight r.v s ≤
        C * P.memoryMass F J n t * P.memoryWeight r.v t := by
    calc
      _ ≤ P.memoryMass F J n t * ∑ s ∈ S,
          ghostReversalFactor d t s * absoluteScaledMemoryGhostKernel F J n r.rho d i t s * P.memoryWeight r.v s :=
        le_of_le_of_eq (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbound s t) <| hm s) (hw s).le) <| by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [hc s t]
        ring
      _ ≤ P.memoryMass F J n t * ∑' s,
          ghostReversalFactor d t s * absoluteScaledMemoryGhostKernel F J n r.rho d i t s * P.memoryWeight r.v s := by
        apply mul_le_mul_of_nonneg_left _ <| hm t
        apply (hr t).2.2.1.sum_le_tsum S
        intro s _
        have hfac : 0 ≤ ghostReversalFactor d t s := by
          apply Finset.prod_nonneg
          intro g _
          exact (zpow_pos (mul_pos hdpos (hV g.val).1) _).le
        exact mul_nonneg (mul_nonneg hfac <| (norm_nonneg _).trans <| hbound t s) (hw s).le
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_left (hr t).2.2.2 <| hm t
        linarith
  simpa only [Real.sqrt_mul_self hC] using
    finite_support_schur (P.memoryMass F J n) (P.memoryWeight r.v)
      K C C hm hw hC hC hrow hcol

/-- Unscaled signed ghosts, with multipliers before choices are combined. -/
theorem ghost_norm_of_tasks
    (phi : (s t : P.MemoryState <| J + F.ell) → GhostChoice s t → ℂ)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1) :
    NormBound (P.memoryMass F J n) (memoryGhostKernel F J n r.rho i phi)
      <| (Real.exp <| 4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card := by
  apply scaled_ghost_domination_of_tasks hAdj hRows F J n r hV hb hmu i 1 <| Or.inl rfl
  intro s t
  rw [show absoluteScaledMemoryGhostKernel F J n r.rho 1 i s t =
      absoluteMemoryGhostKernel F J n r.rho i s t by
    simp only [absoluteScaledMemoryGhostKernel, absoluteMemoryGhostKernel, one_pow, mul_one]]
  apply memoryGhostKernel_norm_le <;> assumption

end

/-! Index multiplicities and zero counts used for local damping cancellation. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups}

section
variable {g : P.Group}

section
variable (z : P.Memory g)

theorem memoryEntry_enumeration :
    (Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z) = z := by
  let v : List.Vector (P.Particle g) z.card := ⟨z.toList, Multiset.length_toList z⟩
  have hl : List.ofFn (memoryEntry z) = z.toList := by
    rw [show memoryEntry z = v.get by funext i; rfl, ← List.Vector.toList_ofFn, List.Vector.ofFn_get]
    rfl
  rw [Finset.val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map, hl, Multiset.coe_toList]

theorem deleteMemoryIndices_eq_map (B : Finset <| Fin z.card) :
    deleteMemoryIndices z B = (Finset.univ \ B).val.map (memoryEntry z) := by
  simp only [deleteMemoryIndices, ← Multiset.map_coe, Finset.coe_toList]

theorem zeroMemoryIndices_card :
    (zeroMemoryIndices z).card = (z.filter (·.2 = 0)).card := by
  calc
    _ = ((Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z) |>.filter
        (·.2 = 0)).card := by
      simp only [Multiset.filter_map, Multiset.card_map]
      rfl
    _ = _ := by rw [memoryEntry_enumeration]

theorem zeroMemoryIndices_delete_card
    (B : Finset <| Fin z.card) (hB : B ⊆ zeroMemoryIndices z) :
    (zeroMemoryIndices <| deleteMemoryIndices z B).card =
      (zeroMemoryIndices z).card - B.card := by
  rw [zeroMemoryIndices_card, deleteMemoryIndices_eq_map,
    Multiset.filter_map, Multiset.card_map]
  have he : (Finset.univ \ B).filter (fun i => (memoryEntry z i).2 = 0) =
      zeroMemoryIndices z \ B := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, zeroMemoryIndices]
    tauto
  change ((Finset.univ \ B).filter fun i => (memoryEntry z i).2 = 0).card = _
  rw [he, Finset.card_sdiff_of_subset hB]

end

theorem zeroMemoryIndices_add_card (z w : P.Memory g) :
    (zeroMemoryIndices <| z + w).card = (zeroMemoryIndices z).card + (zeroMemoryIndices w).card := by
  simp only [zeroMemoryIndices_card, Multiset.filter_add, Multiset.card_add]

theorem zeroMemoryIndices_birth_card {b : ℕ} (p : Fin b → P.Prime g) :
    (zeroMemoryIndices <| zeroBirthBatch p).card = b := by
  rw [zeroMemoryIndices_card]
  rw [show (zeroBirthBatch p).filter (fun u => u.2 = 0) = zeroBirthBatch p by
    apply Multiset.filter_eq_self.mpr
    intro u hu
    unfold zeroBirthBatch at hu
    simp only [Multiset.mem_coe, List.mem_ofFn] at hu
    obtain ⟨i, rfl⟩ := hu
    rfl, zeroBirthBatch_card]

end

theorem ghostChoiceValid_zero_card {M : ℕ} {s t : P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) (g : P.BigGroup) :
    (zeroMemoryIndices <| t.2.2 g).card =
      (zeroMemoryIndices <| s.2.2 g).card - (c.1 g).card + (c.2.1 g).val := by
  simpa only [zeroMemoryIndices_add_card,
    zeroMemoryIndices_delete_card _ _ (hc g).1, zeroMemoryIndices_birth_card] using congrArg (fun z => zeroMemoryIndices z |>.card) (hc g).2 |>.symm

/-- Local rho factors cancel exactly, including old zero multiplicities. -/
theorem local_rho_cancellation (rho q eta V : ℝ) (hρ : rho ≠ 0)
    (Z t b : ℕ) (ht : t ≤ Z) :
    rho ^ Z * (-eta / rho) ^ t * (q / rho ^ (2 : ℕ)) ^ (Z - t) *
      (-eta * V / rho) ^ b * rho ^ (Z - t + b) =
      (-eta) ^ t * q ^ (Z - t) * (-eta * V) ^ b := by
  rw [show rho ^ Z = rho ^ (Z - t) * rho ^ t by rw [← pow_add, ← Nat.sub_add_cancel ht |>.symm]]
  simp only [div_pow, pow_add]
  field_simp [hρ]
  ring

/-- The incoming and outgoing edge damping cancels the ghost normalization. -/
theorem ghostChoiceWeight_rho_cancel (F : FixedData) (n : ℕ) (rho : ℝ) (hρ : rho ≠ 0)
    (i : Fin <| n + 1) {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t)
    (hc : ghostChoiceValid c) :
    rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices <| s.2.2 g).card) *
      ghostChoiceWeight F n rho i c *
      rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices <| t.2.2 g).card) =
        ghostChoiceWeight F n 1 i c := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  simp only [ghostChoiceWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  have hn := congrArg (rho ^ ·) <| ghostChoiceValid_zero_card c hc g
  have ht := Finset.card_le_card (hc g).1
  simp only [div_one, one_pow]
  calc
    _ = (rho ^ (zeroMemoryIndices <| s.2.2 g).card * (-eta F n i / rho) ^ (c.1 g).card *
        (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices <| s.2.2 g).card - (c.1 g).card) *
        (-eta F n i * P.V g.val / rho) ^ (c.2.1 g).val *
        rho ^ ((zeroMemoryIndices (t.2.2 g)).card)) *
        (((c.2.1 g).val.factorial : ℝ)⁻¹ *
          ∏ h : Fin (c.2.1 g).val, tiltedMu F P n g.val (c.2.2 g h)) := by ring
    _ = _ := by
      rw [hn, local_rho_cancellation rho (visitQ F.q n i) (eta F n i) (P.V g.val) hρ _ _ _ ht]
      ring

end

/-! Index-level conservation needed to reconstruct original prime lifespans. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups}

def activePrimes {M : ℕ} (a : P.Labels M) (g : P.Group) : Multiset <| P.Prime g :=
  ∑ i : Fin M, {a g i}

def pendingPrimes {g : P.Group} (z : P.Memory g) : Multiset <| P.Prime g := z.map fun u => u.1

def slotPrimes {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g) (slots : Finset <| Fin M) : Multiset <| P.Prime g :=
  ∑ i ∈ slots, {a i}

def unsharedDroppedSlots {J ell m : ℕ} (ν : Pattern P J ell m) (g : P.Group)
    (stores : Finset <| Fin <| J + ell) : Finset <| Fin <| J + ell :=
  Finset.univ.filter fun i => ¬ ν.shared g i ∧ i ∉ stores

/-- Retrievals cancel once against the old pending indices. Stores cancel once
against unshared source slots. The equality keeps all numerical multiplicities. -/
def EdgeLiveConservationTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m : ℕ) (A : Model F P J m)
    (ν : Pattern P J F.ell m) (forward : Bool) (u : P.Aux J)
    (s t : P.MemoryState <| J + F.ell) (c : TransferChoice s),
    rawEdgeValid A ν forward u s t c → ∀ g : P.BigGroup,
      activePrimes t.2.1 g.val + pendingPrimes (t.2.2 g) +
        slotPrimes (s.2.1 g.val) (unsharedDroppedSlots ν g.val <| c.1 g) =
      activePrimes s.2.1 g.val + pendingPrimes (s.2.2 g) +
        slotPrimes (t.2.1 g.val) (unsharedDroppedSlots ν g.val <| c.2.1 g)

end

/-! Termination removes precisely the selected old indices; births add fresh primes. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups}

section
variable {g : P.Group}

section
variable (z : P.Memory g) (B : Finset <| Fin z.card)

theorem memory_indices_partition :
    deleteMemoryIndices z B + B.val.map (memoryEntry z) = z := by
  have hb : B.val ≤ (Finset.univ : Finset (Fin z.card)).val :=
    Multiset.le_iff_subset B.nodup |>.mpr fun i _ => Finset.mem_univ i
  have he : (Finset.univ \ B).val + B.val = (Finset.univ : Finset (Fin z.card)).val :=
    Multiset.sub_add_cancel hb
  rw [deleteMemoryIndices_eq_map, ← Multiset.map_add, he, memoryEntry_enumeration]

def selectedPendingPrimes :
    Multiset <| P.Prime g := B.val.map fun i => memoryEntry z i |>.1

end

theorem pendingPrimes_add_ghost (z w : P.Memory g) :
    pendingPrimes (z + w) = pendingPrimes z + pendingPrimes w :=
  Multiset.map_add _ _ _

theorem pendingPrimes_birthBatch {b : ℕ} (p : Fin b → P.Prime g) :
    pendingPrimes (zeroBirthBatch p) = ∑ i : Fin b, ({p i} : Multiset (P.Prime g)) := by
  calc
    _ = (List.ofFn p : Multiset (P.Prime g)) := by
      simp only [pendingPrimes, zeroBirthBatch, Multiset.map_coe, List.map_ofFn, Function.comp_def]
    _ = _ := Eq.trans (by
      simp) (sum_singletons_eq_map Finset.univ p).symm

end

theorem ghost_live_conservation {M : ℕ} {s t : P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) (g : P.BigGroup) :
    pendingPrimes (t.2.2 g) + selectedPendingPrimes (s.2.2 g) (c.1 g) =
      pendingPrimes (s.2.2 g) + ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val)) := by
  have hs : pendingPrimes (deleteMemoryIndices (s.2.2 g) <| c.1 g) +
      selectedPendingPrimes (s.2.2 g) (c.1 g) = pendingPrimes (s.2.2 g) := by
    simpa only [pendingPrimes, Multiset.map_add, Multiset.map_map, Function.comp_def,
      selectedPendingPrimes] using (congrArg pendingPrimes <| memory_indices_partition (s.2.2 g) <| c.1 g)
  have ht : pendingPrimes (t.2.2 g) = pendingPrimes (deleteMemoryIndices (s.2.2 g) <| c.1 g) +
      ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val)) := by
    simpa only [pendingPrimes_add_ghost, pendingPrimes_birthBatch] using congrArg pendingPrimes (hc g).2 |>.symm
  rw [ht, add_right_comm, hs]

end

/-! Concrete absolute ghost norm bounds, including local birth phases and cutoffs. -/

section
open Erdos821.Blueprint.Graph
variable {P : PrimeGroups}

theorem actual_projected_ghost_norm (F : FixedData) (J n B : ℕ) (r : MemoryParameters F)
    (hV : ∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (i : Fin <| n + 1)
    (phi : (s t : P.MemoryState <| J + F.ell) → GhostChoice s t → ℂ)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1) :
    NormBound (P.memoryMass F J n)
      (projectKernel (P.memorySize · ≤ B) <| memoryGhostKernel F J n r.rho i phi)
      <| (Real.exp <| 4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card := by
  apply normBound_project
  · positivity
  · exact memoryMass_nonneg F J n (fun g => (hV g).1) hb
  · exact ghost_norm_of_tasks GhostAdjointTask_proof GhostRowsTask_proof F J n r hV hb hmu i phi hphi

end

/-! Eventual analytic facts needed to instantiate the literal memory estimates. -/

section
open Erdos821.Blueprint.Graph

def GhostAnalyticParametersTask (F : FixedData) (r : MemoryParameters F) : Prop :=
  ∃ Cv : ℝ, 0 ≤ Cv ∧ ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups,
    P.Admissible F x →
    (∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax) ∧
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F (N x) p.val) ∧
    (∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P (N x) g.val p ≤ 2) ∧
    (Real.exp <| 4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card ≤ (L x) ^ Cv

def EmptyBoundaryMassTask : Prop :=
  ∀ (F : FixedData) (J : ℕ), ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups,
    P.Admissible F x → ∀ m : ℕ, ∀ A : Model F P J m,
      initialMemoryBoundaryMass A (N x) ≤ 2

def BigPrimeNondivTask : Prop :=
  ∀ (F : FixedData) (C₂ : ℝ), ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups,
    P.Admissible F x → ∀ k : ℤ, 0 < |k| → (|k| : ℝ) ≤ L x ^ C₂ →
      ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ k

end

/-! Every equality-rank expression at a finite cutoff is genuinely summable. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem rankHistory_hasFiniteSupport {β : Type*} [Zero β]
    (A : Model F P J m) (n B : ℕ)
    (pi : Finset <| Finset <| Fin <| Fintype.card <| BirthAddress P (J + F.ell) n B)
    (f : MemoryHistory A n → β) :
    Function.HasFiniteSupport fun H : MemoryHistory A n =>
      if H.Valid ∧ H.Truncated B ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
        f H else 0 := by
  apply @Set.toFinite (MemoryHistory A n) {H | H.Truncated B}
      (truncated_history_finite A n B) |>.subset
  intro H hH
  by_contra hn
  exact hH (ite_eq_right (hn ·.2.1))

variable (A : Model F P J m) (n B : ℕ) (rho theta : ℝ)
  (pi : Finset <| Finset <| Fin <| Fintype.card <| BirthAddress P (J + F.ell) n B)

theorem highRankHistoryExpression_summable :
    Summable fun H : MemoryHistory A n =>
      if H.Valid ∧ H.Truncated B ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
        ‖H.Weight rho theta‖ else 0 :=
  summable_of_hasFiniteSupport (rankHistory_hasFiniteSupport A n B pi (‖·.Weight rho theta‖))

theorem lowRankHistoryExpression_norm_le :
    ‖lowRankHistoryExpression A n B rho theta pi‖ ≤
      highRankHistoryExpression A n B rho theta pi := by
  let f (H : MemoryHistory A n) : ℂ :=
    if H.Valid ∧ H.Truncated B ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
      H.Weight rho theta else 0
  have he (H : MemoryHistory A n) : ‖f H‖ =
      if H.Valid ∧ H.Truncated B ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
        ‖H.Weight rho theta‖ else 0 := by
    simp only [f, apply_ite norm, norm_zero]
  have hs : Summable (‖f ·‖) := by
    simp_rw [he]
    exact highRankHistoryExpression_summable A n B rho theta pi
  simpa only [lowRankHistoryExpression, highRankHistoryExpression, he] using
    norm_tsum_le_tsum_norm hs

end

/-! The actual truncated history sum admits the finite equality-rank expansion. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (A : Model F P J m) (n B : ℕ)

def truncatedHistories : Finset <| MemoryHistory A n :=
  @Set.toFinite (MemoryHistory A n) {H | H.Truncated B}
    (truncated_history_finite A n B) |>.toFinset

theorem mem_truncatedHistories (H : MemoryHistory A n) :
    H ∈ truncatedHistories A n B ↔ H.Truncated B := by
  simp only [truncatedHistories, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

variable (rho theta : ℝ)

def truncatedDistinctMemoryExpression : ℂ :=
  ∑' H : MemoryHistory A n,
    if H.Valid ∧ H.Truncated B ∧ H.DistinctBirths then H.Weight rho theta else 0

theorem truncatedDistinctMemoryExpression_eq_sum :
    truncatedDistinctMemoryExpression A n B rho theta =
      ∑ H ∈ truncatedHistories A n B,
        if H.Valid ∧ H.DistinctBirths then H.Weight rho theta else 0 := by
  unfold truncatedDistinctMemoryExpression
  rw [tsum_eq_sum (s := truncatedHistories A n B) fun H hH =>
    ite_eq_right fun hp => hH <| mem_truncatedHistories A n B H |>.mpr hp.2.1]
  apply Finset.sum_congr rfl
  intro H hH
  simp only [mem_truncatedHistories A n B H |>.mp hH, true_and]

theorem lowRankHistoryExpression_eq_sum
    (pi : Finset <| Finset <| Fin <| Fintype.card <| BirthAddress P (J + F.ell) n B) :
    lowRankHistoryExpression A n B rho theta pi =
      ∑ H ∈ truncatedHistories A n B,
        if H.Valid ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
          H.Weight rho theta else 0 := by
  unfold lowRankHistoryExpression
  rw [tsum_eq_sum (s := truncatedHistories A n B) fun H hH =>
    ite_eq_right fun hp => hH <| mem_truncatedHistories A n B H |>.mpr hp.2.1]
  apply Finset.sum_congr rfl
  intro H hH
  simp only [mem_truncatedHistories A n B H |>.mp hH, true_and]

end

theorem weighted_distinct_expansion {A : Model F P J m} {n : ℕ}
    (H : MemoryHistory A n) (B : ℕ) (hH : H.Truncated B) (w : ℂ) :
    (if H.DistinctBirths then w else 0) =
      ∑ pi ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        (birthMobius pi : ℂ) *
          if birthEvent (H.performedFin B) (H.valueFin B) pi then w else 0 := by
  simpa only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, Finset.sum_mul,
    ite_mul, mul_ite, one_mul, zero_mul, mul_zero] using (congrArg (fun z : ℤ => (z : ℂ) * w) <| H.distinct_birth_expansion_history B hH)

theorem truncatedDistinctMemoryExpression_rank_expansion (A : Model F P J m) (n B : ℕ)
    (rho theta : ℝ) :
    truncatedDistinctMemoryExpression A n B rho theta =
      ∑ pi ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        (birthMobius pi : ℂ) * lowRankHistoryExpression A n B rho theta pi := by
  rw [truncatedDistinctMemoryExpression_eq_sum]
  simp_rw [lowRankHistoryExpression_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H hH
  by_cases hv : H.Valid
  · simp only [hv, true_and]
    exact weighted_distinct_expansion H B (mem_truncatedHistories A n B H |>.mp hH)
      <| H.Weight rho theta
  · simp only [hv, false_and, ite_false, mul_zero, Finset.sum_const_zero]

end

/-! Exact cutoff decomposition with finite-support convergence and the concrete tail bound. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem distinct_history_guard_hasFiniteSupport {β : Type*} [Zero β]
    (A : Model F P J m) (n : ℕ) (guard : MemoryHistory A n → Prop)
    (f : MemoryHistory A n → β) :
    Function.HasFiniteSupport fun H : MemoryHistory A n =>
      if H.Valid ∧ H.DistinctBirths ∧ guard H then f H else 0 := by
  apply @Set.toFinite (MemoryHistory A n) {H | H.Valid ∧ H.DistinctBirths}
      (MemoryHistory.valid_distinct_finite A n) |>.subset
  intro H hH
  by_contra hn
  exact hH <| ite_eq_right fun hp => hn ⟨hp.1, hp.2.1⟩

variable (A : Model F P J m) (n B : ℕ)

section
variable (rho theta : ℝ)

def memoryTailExpression : ℂ :=
  ∑' H : MemoryHistory A n,
    if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then H.Weight rho theta else 0

theorem memoryTailExpression_summable :
    Summable fun H : MemoryHistory A n =>
      if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then H.Weight rho theta else 0 := by
  apply summable_of_hasFiniteSupport
  convert distinct_history_guard_hasFiniteSupport A n (¬ ·.Truncated B)
    (·.Weight rho theta) using 1
  grind

theorem memoryTailExpression_abs_summable :
    Summable fun H : MemoryHistory A n =>
      if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then ‖H.Weight rho theta‖ else 0 := by
  apply summable_of_hasFiniteSupport
  convert distinct_history_guard_hasFiniteSupport A n (¬ ·.Truncated B)
    (‖·.Weight rho theta‖) using 1
  grind

theorem truncatedDistinctMemoryExpression_summable :
    Summable fun H : MemoryHistory A n =>
      if H.Valid ∧ H.Truncated B ∧ H.DistinctBirths then H.Weight rho theta else 0 := by
  apply summable_of_hasFiniteSupport
  convert distinct_history_guard_hasFiniteSupport A n (fun H => H.Truncated B)
    (·.Weight rho theta) using 1
  grind

theorem distinctMemoryExpression_split :
    distinctMemoryExpression A n rho theta =
      truncatedDistinctMemoryExpression A n B rho theta + memoryTailExpression A n B rho theta := by
  unfold distinctMemoryExpression truncatedDistinctMemoryExpression memoryTailExpression
  rw [← truncatedDistinctMemoryExpression_summable A n B rho theta |>.tsum_add
    <| memoryTailExpression_summable A n B rho theta]
  apply tsum_congr
  grind

theorem memoryTailExpression_norm_le :
    ‖memoryTailExpression A n B rho theta‖ ≤
      ∑' H : MemoryHistory A n,
        if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then ‖H.Weight rho theta‖ else 0 := by
  let f (H : MemoryHistory A n) : ℂ :=
    if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then H.Weight rho theta else 0
  have hs : Summable (‖f ·‖) := by
    simpa only [f, apply_ite norm, norm_zero] using memoryTailExpression_abs_summable A n B rho theta
  simpa only [memoryTailExpression, f, apply_ite norm, norm_zero] using norm_tsum_le_tsum_norm hs

end

theorem distinctMemoryExpression_norm_le_cutoff
    (rho v theta CG CE : ℝ) (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hG : ∀ (i : Fin <| n + 1) (s : P.MemoryState <| J + F.ell),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ≤
        CG * P.memoryWeight v s)
    (hE : ∀ (i : Fin n) (s : P.MemoryState <| J + F.ell),
      Summable (fun t => absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ≤
        CE * P.memoryWeight v s) :
    ‖distinctMemoryExpression A n rho theta‖ ≤
      ‖truncatedDistinctMemoryExpression A n B rho theta‖ +
        (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
          CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n := by
  rw [distinctMemoryExpression_split A n B rho theta]
  apply norm_add_le _ _ |>.trans
  exact add_le_add le_rfl <| memoryTailExpression_norm_le A n B rho theta |>.trans
    <| MemoryTailTask_proof F P J m n A rho v theta CG CE hv hCG hCE hG hE B

end

/-! Quantitative assembly of the high/low equality-rank restoration. -/

section
open Erdos821.Blueprint.Graph

def RestoredMemoryNormTask (F : FixedData) (r : MemoryParameters F) : Prop :=
  GhostAnalyticParametersTask F r → EmptyBoundaryMassTask →
  MemoryEdgeAbsoluteTask F r → MemoryRareTask F r → MemoryCleanTask F r →
  WholeEdgeContractionTask F r → LowRankMemoryTask → HighRankMemoryTask F r →
  ∀ E : ℝ, 0 < E → ∃ Eid : ℝ, 0 < Eid ∧
    ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ C₂ : ℝ, ∃ x₀ : ℝ,
      ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, A.patternMass ≤ L x ^ C₁ →
      0 < |A.k| → (|A.k| : ℝ) ≤ L x ^ C₂ →
      (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) <| L x ^ (-Eid)) →
      ∀ theta : ℝ,
        ‖truncatedDistinctMemoryExpression A (N x) (memoryCutoff x) r.rho theta‖ ≤
          L x ^ (-E * (N x : ℝ))

end

/-! Pointwise scalar assembly of cutoff, tail and physical CRT estimates. -/

section
open Erdos821.Blueprint.Graph
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem full_memory_norm_le_two (A : Model F P J m) (n B : ℕ)
    (rho v theta CG CE U V : ℝ) (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hG : ∀ (i : Fin <| n + 1) (s : P.MemoryState <| J + F.ell),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ≤
        CG * P.memoryWeight v s)
    (hE : ∀ (i : Fin n) (s : P.MemoryState <| J + F.ell),
      Summable (fun t => absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ≤
        CE * P.memoryWeight v s)
    (hTrunc : ‖truncatedDistinctMemoryExpression A n B rho theta‖ ≤ U)
    (hCost : CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n ≤ V)
    (hGain : (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) * V ≤ U) :
    ‖distinctMemoryExpression A n rho theta‖ ≤ 2 * U := by
  have ht : (2 : ℝ) ^
        (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
        CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n ≤ U := le_of_eq_of_le (by ring) <| le_trans (mul_le_mul_of_nonneg_left hCost <| zpow_nonneg (by norm_num) _) hGain
  exact distinctMemoryExpression_norm_le_cutoff A n B rho v theta CG CE hv hCG hCE hG hE |>.trans
    <| add_le_add hTrunc ht |>.trans_eq <| by ring

theorem averagedMoment_le_of_bounds (hPath : PhysicalPathExpansionTask)
    (A : Model F P J m) (r : ℕ) (hr : 0 < r) (X epsilon C D : ℝ) (heps : 0 ≤ epsilon)
    (hreplace : ∀ Q : ResiduePath A <| 2 * r, Q.Valid →
      |(dyad X |>.card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor (2 * r) (visitQ F.q <| 2 * r) Q.offset Q.active z -
        P.residueExpectation (2 * r) (visitQ F.q <| 2 * r) Q.offset Q.active| ≤
      epsilon * P.residueExpectation (2 * r) (visitQ F.q <| 2 * r) Q.offset Q.active)
    (hClosed : ‖closedResidueExpression A <| 2 * r‖ ≤ C)
    (hAbs : closedAbsoluteResidueExpression A (2 * r) ≤ D) :
    A.averagedMoment r X ≤ C + epsilon * D := by
  have hdiff := averagedMoment_replacement_bound A hPath r hr X epsilon hreplace
  have hreal := Complex.re_le_norm <| closedResidueExpression A <| 2 * r
  have habs := le_abs_self <| A.averagedMoment r X - (closedResidueExpression A <| 2 * r).re
  nlinarith

end

/-! The final tail integration preserves the transference parameter order. -/

open Erdos821.Blueprint.Graph

variable (F : FixedData) (r : MemoryParameters F)

def UniformTruncatedMemoryEstimate : Prop :=
  ∀ E : ℝ, 0 < E → ∃ Eid : ℝ, 0 < Eid ∧
    ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ C₂ : ℝ, ∃ x₀ : ℝ,
      ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, A.patternMass ≤ L x ^ C₁ →
      0 < |A.k| → (|A.k| : ℝ) ≤ L x ^ C₂ →
      (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) <| L x ^ (-Eid)) →
      ∀ theta : ℝ,
        ‖truncatedDistinctMemoryExpression A (N x) (memoryCutoff x) r.rho theta‖ ≤
          L x ^ (-E * (N x : ℝ))

def UniformFullMemoryEstimate : Prop :=
  ∀ E : ℝ, 0 < E → ∃ Eid : ℝ, 0 < Eid ∧
    ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ C₂ : ℝ, ∃ x₀ : ℝ,
      ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, A.patternMass ≤ L x ^ C₁ →
      0 < |A.k| → (|A.k| : ℝ) ≤ L x ^ C₂ →
      (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) <| L x ^ (-Eid)) →
      ∀ theta : ℝ,
        ‖distinctMemoryExpression A (N x) r.rho theta‖ ≤ L x ^ (-E * (N x : ℝ))

def FullMemoryNormTask : Prop :=
  GhostAnalyticParametersTask F r → EmptyBoundaryMassTask → MemoryEdgeAbsoluteTask F r →
    UniformTruncatedMemoryEstimate F r → TailAbsorptionTask → UniformFullMemoryEstimate F r

end Erdos821.S2Core
