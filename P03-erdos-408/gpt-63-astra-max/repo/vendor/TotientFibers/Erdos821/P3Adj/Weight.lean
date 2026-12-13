module

public import Erdos821.S2.PhysicalCompatibility

@[expose] public noncomputable section

namespace Erdos821.P3Adj

section
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {g : P.Group}

/-- Index enumeration counts each particle value correctly. -/
lemma count_eq_card_filter (z : P.Memory g) (u : P.Particle g) :
    z.count u = (Finset.univ.filter (memoryEntry z · = u)).card := by
  have hlen := Multiset.length_toList z
  rw [show z.count u = z.toList.count u by
    conv_lhs => rw [← Multiset.coe_toList z]
    rw [Multiset.coe_count]]
  let v : List.Vector (P.Particle g) z.card := ⟨z.toList, by rw [hlen]⟩
  have hvec : v.toList.count u = z.toList.count u := rfl
  rw [← hvec, ← Fin.card_filter_univ_eq_vector_get_eq_count u v]
  rfl

/-- Deletion keeps exactly the unremoved indices. -/
lemma delete_card (z : P.Memory g) (A : Finset <| Fin z.card) :
    (deleteMemoryIndices z A).card = (Finset.univ \ A).card := by
  unfold deleteMemoryIndices
  simp

/-- Deletion count per particle value via remaining indices. -/
lemma delete_count_eq (s : P.Memory g) (A : Finset <| Fin s.card)
    (v : P.Particle g) :
    (deleteMemoryIndices s A).count v =
    ((Finset.univ \ A).filter (memoryEntry s · = v)).card := by
  unfold deleteMemoryIndices
  rw [show ((((Finset.univ \ A).toList.map <| memoryEntry s : List (P.Particle g)) : P.Memory g))
      = (((Finset.univ \ A).val).map <| memoryEntry s) by
    rw [← Finset.coe_toList, Multiset.map_coe], Multiset.count_map]
  have hpred : (((Finset.univ \ A).val).filter (v = memoryEntry s ·))
      = (((Finset.univ \ A).val).filter (memoryEntry s · = v)) := by
    apply Multiset.filter_congr
    intro a _
    exact eq_comm
  rw [hpred]
  rfl

/-- Ordered birth batch has the declared length. -/
lemma birth_card {b : ℕ} (p : Fin b → P.Prime g) :
    (zeroBirthBatch (P := P) (g := g) p).card = b := by
  unfold zeroBirthBatch
  simp

end

section
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable

section
variable {P : PrimeGroups}

section
variable (F : FixedData) (n : ℕ) (rho : ℝ) (i : Fin <| n + 1) (g : P.BigGroup)
  (s0 t0 : P.Memory g.val) (A : Finset <| Fin s0.card) (b : Fin <| t0.card + 1)
  (p : Fin b.val → P.Prime g.val)

def singleWeight : ℝ :=
  (-eta F n i / rho) ^ A.card *
  (visitQ F.q n i / rho ^ (2 : ℕ)) ^
    ((zeroMemoryIndices s0).card - A.card) *
  ((b.val.factorial : ℝ)⁻¹) *
  (-eta F n i * P.V g.val / rho) ^ b.val *
  ∏ h : Fin b.val, tiltedMu F P n g.val (p h)

def singleValid : Prop :=
  A ⊆ zeroMemoryIndices s0 ∧
    deleteMemoryIndices s0 A + zeroBirthBatch p = t0

end

def singleKernel (F : FixedData) (n : ℕ) (rho d : ℝ) (i : Fin <| n + 1)
    (g : P.BigGroup) (s0 t0 : P.Memory g.val) : ℝ :=
  ∑ A : Finset (Fin s0.card), ∑ b : Fin (t0.card + 1),
    ∑ p : Fin b.val → P.Prime g.val,
      if singleValid g s0 t0 A b p then
        |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
      else 0

end
variable {P : PrimeGroups} (F : FixedData) (J n : ℕ) (rho d : ℝ) (i : Fin <| n + 1)
  (s t : P.MemoryState <| J + F.ell)

lemma globalSummand_eq_prod (c : GhostChoice s t) :
    (if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c else 0) =
    ∏ g : P.BigGroup,
      (if singleValid g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) <| c.2.2 g then
        |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) <| c.2.2 g| *
          d ^ (c.2.1 g).val
      else 0) := by
  by_cases hvalid : ghostChoiceValid c
  · rw [ite_eq_left hvalid]
    have hsingle : ∀ g, singleValid g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) <| c.2.2 g := fun g => hvalid g
    rw [Finset.prod_congr rfl fun g _ => ite_eq_left <| hsingle g]
    have hweight : ghostChoiceWeight F n rho i c =
        ∏ g, singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g) := rfl
    rw [hweight, Finset.abs_prod]
    have hbirth : ghostBirthCount c = ∑ g : P.BigGroup, (c.2.1 g).val := rfl
    rw [hbirth, ← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_mul_distrib]
  · rw [ite_eq_right hvalid]
    have hneg : ∃ g0 : P.BigGroup, ¬ singleValid g0 (s.2.2 g0) (t.2.2 g0) (c.1 g0) (c.2.1 g0) (c.2.2 g0) := by
      by_contra hcon
      push Not at hcon
      apply hvalid
      intro g
      exact hcon g
    obtain ⟨g0, hg0⟩ := hneg
    have hzero : (∏ g : P.BigGroup,
      (if singleValid g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) <| c.2.2 g then
        |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) <| c.2.2 g| *
          d ^ (c.2.1 g).val
      else 0)) = 0 := by
      apply Finset.prod_eq_zero <| Finset.mem_univ g0
      rw [ite_eq_right hg0]
    rw [hzero]

lemma globalSum_split :
    (∑ c : GhostChoice s t,
      (if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c else 0)) =
    ∑ A : ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)),
    ∑ b : ((g : P.BigGroup) → Fin ((t.2.2 g).card + 1)),
    ∑ p : ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val),
      (∏ g : P.BigGroup,
        (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) <| p g then
          |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) <| p g| *
            d ^ (b g).val
        else 0)) := by
  have hsplit : ∀ f : GhostChoice s t → ℝ,
    ∑ c, f c = ∑ A, ∑ b, ∑ p : ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val), f (A, ⟨b, p⟩) := by
    intro f
    simp only [GhostChoice]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro A _
    rw [Fintype.sum_sigma]
  rw [hsplit]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro p _
  rw [globalSummand_eq_prod F J n rho d i s t (A, ⟨b, p⟩)]

lemma interchange_p (A : (g : P.BigGroup) → Finset (Fin (s.2.2 g).card))
    (b : (g : P.BigGroup) → Fin ((t.2.2 g).card + 1)) :
    (∑ p : ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val),
      ∏ g : P.BigGroup,
        (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) <| p g then
          |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) <| p g| *
            d ^ (b g).val
        else 0)) =
    ∏ g : P.BigGroup, ∑ p_g : Fin (b g).val → P.Prime g.val,
      (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g then
        |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g| * d ^ (b g).val
      else 0) := by
  have h := Finset.prod_univ_sum
    (t := fun g : P.BigGroup => (Finset.univ : Finset (Fin (b g).val → P.Prime g.val)))
    (f := fun g : P.BigGroup => fun p_g : Fin (b g).val → P.Prime g.val =>
      (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g then
        |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g| * d ^ (b g).val
      else 0))
  exact h.symm

lemma interchange_b
    (G : ∀ g : P.BigGroup, Fin ((t.2.2 g).card + 1) → ℝ) :
    (∑ b : ((g : P.BigGroup) → Fin ((t.2.2 g).card + 1)), ∏ g, G g (b g)) =
    ∏ g, ∑ b_g : Fin ((t.2.2 g).card + 1), G g b_g := by
  have h := Finset.prod_univ_sum
    (t := fun g : P.BigGroup => (Finset.univ : Finset (Fin <| (t.2.2 g).card + 1)))
    (f := fun g : P.BigGroup => G g)
  exact h.symm

lemma interchange_A (G : ∀ g : P.BigGroup, Finset (Fin (s.2.2 g).card) → ℝ) :
    (∑ A : ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)), ∏ g, G g (A g)) =
    ∏ g, ∑ A_g : Finset (Fin (s.2.2 g).card), G g A_g := by
  have h := Finset.prod_univ_sum
    (t := fun g : P.BigGroup => (Finset.univ : Finset (Finset <| Fin (s.2.2 g).card)))
    (f := fun g : P.BigGroup => G g)
  exact h.symm

lemma globalKernel_eq_prod (hcoord : s.1 = t.1 ∧ s.2.1 = t.2.1) :
    absoluteScaledMemoryGhostKernel F J n rho d i s t =
    ∏ g : P.BigGroup, singleKernel F n rho d i g (s.2.2 g) (t.2.2 g) := by
  unfold absoluteScaledMemoryGhostKernel singleKernel
  rw [ite_eq_left hcoord]
  rw [globalSum_split F J n rho d i s t]
  calc
    (∑ A : ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)),
      ∑ b : ((g : P.BigGroup) → Fin ((t.2.2 g).card + 1)),
      ∑ p : ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val),
        ∏ g, (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) <| p g then
          |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) <| p g| * d ^ (b g).val else 0))
      = ∑ A : ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)),
        ∑ b : ((g : P.BigGroup) → Fin ((t.2.2 g).card + 1)),
        ∏ g : P.BigGroup, ∑ p_g : Fin (b g).val → P.Prime g.val,
          (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g then
            |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g| * d ^ (b g).val else 0) := by
        apply Finset.sum_congr rfl
        intro A _
        apply Finset.sum_congr rfl
        intro b _
        exact interchange_p F J n rho d i s t A b
    _ = ∑ A : ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)),
        ∏ g : P.BigGroup, ∑ b_g : Fin ((t.2.2 g).card + 1),
          ∑ p_g : Fin b_g.val → P.Prime g.val,
            (if singleValid g (s.2.2 g) (t.2.2 g) (A g) b_g p_g then
              |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) b_g p_g| * d ^ b_g.val else 0) := by
        apply Finset.sum_congr rfl
        intro A _
        exact interchange_b F J t
          fun g b_g => ∑ p_g : Fin b_g.val → P.Prime g.val,
            (if singleValid g (s.2.2 g) (t.2.2 g) (A g) b_g p_g then
              |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) b_g p_g| * d ^ b_g.val else 0)
    _ = ∏ g : P.BigGroup, ∑ A_g : Finset (Fin (s.2.2 g).card),
        ∑ b_g : Fin ((t.2.2 g).card + 1),
        ∑ p_g : Fin b_g.val → P.Prime g.val,
          (if singleValid g (s.2.2 g) (t.2.2 g) A_g b_g p_g then
            |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) A_g b_g p_g| * d ^ b_g.val else 0) := by
        exact interchange_A F J s
          fun g A_g => ∑ b_g : Fin ((t.2.2 g).card + 1),
            ∑ p_g : Fin b_g.val → P.Prime g.val,
              (if singleValid g (s.2.2 g) (t.2.2 g) A_g b_g p_g then
                |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) A_g b_g p_g| * d ^ b_g.val else 0)

end

section
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {g : P.BigGroup} {b : ℕ} (m : P.Memory g.val)

/-- Birth fiber: ordered prime batches giving multiset `m`. -/
def fiberP (m : P.Memory g.val) (b : ℕ) : Finset (Fin b → P.Prime g.val) :=
  Finset.univ.filter fun p => zeroBirthBatch (P := P) (g := g.val) p = m

/-- Birth multiset must be zero-only and card-correct. -/
def birthValid (m : P.Memory g.val) (b : ℕ) : Prop :=
  m.card = b ∧ ∀ v : P.Particle g.val, v.2 ≠ 0 → m.count v = 0

/-- Every element of a zero-only multiset has zero residue. -/
lemma zero_of_mem_of_valid {m : P.Memory g.val} {b : ℕ}
    (hvalid : birthValid (P := P) (g := g) m b) {v : P.Particle g.val}
    (hv : v ∈ m) : v.2 = 0 := by
  by_contra hne
  have hpos := Multiset.count_pos.mpr hv
  have hz := hvalid.2 v hne
  omega

lemma fiberP_card :
    (fiberP (P := P) (g := g) m b).card =
    if birthValid (P := P) (g := g) m b then
      b.factorial / ∏ v : P.Particle g.val, (m.count v).factorial
    else 0 := by
  induction b generalizing m with
  | zero =>
    simp only [fiberP]
    by_cases h : birthValid (P := P) (g := g) m 0
    · rw [ite_eq_left h]
      have hcard : m.card = 0 := h.1
      have hm0 : m = 0 := Multiset.card_eq_zero.mp hcard
      rw [hm0]
      have hof : ∀ p : Fin 0 → P.Prime g.val,
          zeroBirthBatch (P := P) (g := g.val) p = 0 := by
        intro p
        unfold zeroBirthBatch
        rw [List.ofFn_zero]
        rfl
      have hfilter : Finset.univ.filter (fun p : Fin 0 → P.Prime g.val =>
          zeroBirthBatch (P := P) (g := g.val) p = 0) = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hof p
      rw [hfilter]
      simp
    · rw [ite_eq_right h]
      by_cases hcard : m.card = 0
      · have hm0 : m = 0 := Multiset.card_eq_zero.mp hcard
        rw [hm0] at h
        have hzero : ∀ v : P.Particle g.val, v.2 ≠ 0 → (0 : P.Memory g.val).count v = 0 := by
          intro v _
          exact Multiset.count_zero v
        exact absurd ⟨by simp, hzero⟩ h
      · have hne : ∀ p : Fin 0 → P.Prime g.val,
            ¬ (zeroBirthBatch (P := P) (g := g.val) p = m) := by
          intro p hp
          have hc : (zeroBirthBatch (P := P) (g := g.val) p).card = 0 := birth_card p
          rw [hp] at hc
          exact hcard hc
        have hempty : Finset.univ.filter (fun p : Fin 0 → P.Prime g.val =>
            zeroBirthBatch (P := P) (g := g.val) p = m) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hne p hp
        rw [hempty, Finset.card_empty]
  | succ b ih =>
    simp only [fiberP]
    by_cases h : birthValid (P := P) (g := g) m (b + 1)
    · rw [ite_eq_left h]
      obtain ⟨hcard, hzero⟩ := h
      -- Head particle of a valid batch lies in m.toFinset
      have hhead : ∀ p : Fin (b + 1) → P.Prime g.val,
          zeroBirthBatch (P := P) (g := g.val) p = m →
          ((⟨p 0, 0⟩ : P.Particle g.val)) ∈ m.toFinset := by
        intro p hp
        have hmem_list : (⟨p 0, 0⟩ : P.Particle g.val) ∈
            List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val)) := by
          have hof : List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val))
              = (⟨p 0, 0⟩ : P.Particle g.val) ::
                List.ofFn (fun i : Fin b => (⟨p i.succ, 0⟩ : P.Particle g.val)) := by
            conv_lhs => rw [List.ofFn_succ]
          rw [hof]
          exact List.mem_cons_self
        have hmem_multi : (⟨p 0, 0⟩ : P.Particle g.val) ∈
            (zeroBirthBatch (P := P) (g := g.val) p) := by
          unfold zeroBirthBatch
          simp
        rw [hp] at hmem_multi
        exact Multiset.mem_toFinset.mpr hmem_multi
      -- Tail batch gives the erased multiset
      have htail : ∀ (v : P.Particle g.val) (p : Fin (b + 1) → P.Prime g.val),
          ((⟨p 0, 0⟩ : P.Particle g.val)) = v →
          zeroBirthBatch (P := P) (g := g.val) p = m →
          zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v := by
        intro v p hv hp
        have hof : List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val))
            = (⟨p 0, 0⟩ : P.Particle g.val) ::
              List.ofFn (fun i : Fin b => (⟨p i.succ, 0⟩ : P.Particle g.val)) := by
          conv_lhs => rw [List.ofFn_succ]
        have hcoe : (zeroBirthBatch (P := P) (g := g.val) p)
            = (⟨p 0, 0⟩ : P.Particle g.val) ::ₘ
              (zeroBirthBatch (P := P) (g := g.val) fun i : Fin b => p i.succ) := by
          unfold zeroBirthBatch
          rw [hof, Multiset.cons_coe]
        rw [hcoe] at hp
        rw [hv] at hp
        have hv_mem : v ∈ m := by
          have hmem : v ∈ v ::ₘ
              (zeroBirthBatch (P := P) (g := g.val) fun i : Fin b => p i.succ) :=
            Multiset.mem_cons_self v _
          rw [hp] at hmem
          exact hmem
        have herase : v ::ₘ (m.erase v) = m := Multiset.cons_erase hv_mem
        have hcons : v ::ₘ (zeroBirthBatch (P := P) (g := g.val) fun i : Fin b => p i.succ)
            = v ::ₘ (m.erase v) := by
          have hmp_eq1 : v ::ₘ
              (zeroBirthBatch (P := P) (g := g.val) fun i : Fin b => p i.succ) = m := by
            exact hp
          exact hmp_eq1.trans herase.symm
        exact (Multiset.cons_inj_right v).mp hcons
      -- Fiber splits by head particle; sum head fibers via IH
      have hsplit : Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
          zeroBirthBatch (P := P) (g := g.val) p = m)
          = m.toFinset.biUnion (fun v =>
            Finset.univ.filter fun p : Fin (b + 1) → P.Prime g.val =>
              ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
              zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v) := by
        apply Finset.ext
        intro p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Multiset.mem_toFinset]
        constructor
        · intro hp
          have hv_mem : ((⟨p 0, 0⟩ : P.Particle g.val)) ∈ m := by
            have hmem_list : (⟨p 0, 0⟩ : P.Particle g.val) ∈
                List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val)) := by
              have hof : List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val))
                  = (⟨p 0, 0⟩ : P.Particle g.val) ::
                    List.ofFn (fun i : Fin b => (⟨p i.succ, 0⟩ : P.Particle g.val)) := by
                conv_lhs => rw [List.ofFn_succ]
              rw [hof]
              exact List.mem_cons_self
            have hmem_multi : (⟨p 0, 0⟩ : P.Particle g.val) ∈
                (zeroBirthBatch (P := P) (g := g.val) p) := by
              unfold zeroBirthBatch
              simp
            rw [hp] at hmem_multi
            exact hmem_multi
          exact ⟨(⟨p 0, 0⟩ : P.Particle g.val), hv_mem, rfl,
            htail _ p rfl hp⟩
        · rintro ⟨v, hv_mem, hv_eq, htail_eq⟩
          have hof : List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val))
              = (⟨p 0, 0⟩ : P.Particle g.val) ::
                List.ofFn (fun i : Fin b => (⟨p i.succ, 0⟩ : P.Particle g.val)) := by
            conv_lhs => rw [List.ofFn_succ]
          have hcoe : (zeroBirthBatch (P := P) (g := g.val) p)
              = (⟨p 0, 0⟩ : P.Particle g.val) ::ₘ
                (zeroBirthBatch (P := P) (g := g.val) fun i : Fin b => p i.succ) := by
            unfold zeroBirthBatch
            rw [hof, Multiset.cons_coe]
          rw [hcoe, hv_eq, htail_eq]
          exact Multiset.cons_erase hv_mem
      rw [hsplit]
      -- Disjoint head fibers; sum via IH
      have hdisj : ∀ v ∈ m.toFinset, ∀ w ∈ m.toFinset, v ≠ w →
          Disjoint (Finset.univ.filter fun p : Fin (b + 1) → P.Prime g.val =>
            ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
            zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v)
          (Finset.univ.filter fun p : Fin (b + 1) → P.Prime g.val =>
            ((⟨p 0, 0⟩ : P.Particle g.val)) = w ∧
            zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase w) := by
        intro v _ w _ hvw
        apply Finset.disjoint_filter.mpr
        intro p _ hpa hpb
        exact hvw <| hpa.1.symm.trans hpb.1
      have hcard_sum : (m.toFinset.biUnion fun v =>
          Finset.univ.filter fun p : Fin (b + 1) → P.Prime g.val =>
            ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
            zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v).card
          = ∑ v ∈ m.toFinset,
            (Finset.univ.filter fun p : Fin (b + 1) → P.Prime g.val =>
              ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
              zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v).card := by
        apply Finset.card_biUnion
        intro v hv w hw hvw
        exact hdisj v (Finset.mem_coe.mp hv) w (Finset.mem_coe.mp hw) hvw
      -- Erased multisets stay zero-only with card b
      have herase_valid : ∀ v ∈ m.toFinset, birthValid (P := P) (g := g) (m.erase v) b := by
        intro v hv
        have hv_mem : v ∈ m := Multiset.mem_toFinset.mp hv
        have hcard_erase : (m.erase v).card = b := by
          have hcard : (m.erase v).card + 1 = m.card :=
            Multiset.card_erase_add_one hv_mem
          omega
        refine ⟨hcard_erase, fun w hw => ?_⟩
        have hle : (m.erase v).count w ≤ m.count w :=
          Multiset.count_le_of_le w <| Multiset.erase_le v m
        have hz := hzero w hw
        omega
      have hhead_card : ∀ v ∈ m.toFinset,
          (Finset.univ.filter fun p : Fin (b + 1) → P.Prime g.val =>
            ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
            zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v).card
          = (fiberP (P := P) (g := g) (m.erase v) b).card := by
        intro v hv
        apply Finset.card_bij fun p _ => (fun i : Fin b => p i.succ)
        · intro p hp
          simp only [fiberP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp.2
        · intro p1 hp1 p2 hp2 heq
          have h0_1 : ((⟨p1 0, 0⟩ : P.Particle g.val)) = v :=
            (Finset.mem_filter.mp hp1).2.1
          have h0_2 : ((⟨p2 0, 0⟩ : P.Particle g.val)) = v :=
            (Finset.mem_filter.mp hp2).2.1
          have hfst : p1 0 = p2 0 := by
            have e1 : p1 0 = ((((⟨p1 0, 0⟩ : P.Particle g.val))) : P.Particle g.val).1 := rfl
            have e2 : p2 0 = ((((⟨p2 0, 0⟩ : P.Particle g.val))) : P.Particle g.val).1 := rfl
            rw [e1, e2, h0_1, h0_2]
          have htail_eq : (fun i : Fin b => p1 i.succ) = (fun i : Fin b => p2 i.succ) := heq
          have hp1_eq : p1 = Fin.cons (p1 0) (fun i : Fin b => p1 i.succ) := by
            exact (Fin.cons_self_tail p1).symm
          have hp2_eq : p2 = Fin.cons (p2 0) (fun i : Fin b => p2 i.succ) := by
            exact (Fin.cons_self_tail p2).symm
          have hhead_eq : p1 0 = p2 0 := hfst
          rw [hhead_eq, htail_eq] at hp1_eq
          rw [hp1_eq]
          exact hp2_eq.symm
        · intro p' hp'
          simp only [fiberP, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
          -- prime head from particle v
          have hv_mem : v ∈ m := Multiset.mem_toFinset.mp hv
          have hv_zero : v.2 = 0 := zero_of_mem_of_valid ⟨hcard, hzero⟩ hv_mem
          have hmk : ((⟨v.1, 0⟩ : P.Particle g.val)) = v := by
            have e : v = ⟨v.1, v.2⟩ := rfl
            rw [hv_zero] at e
            exact e.symm
          have hfun_eq : (fun i : Fin b => (Fin.cons (α := fun _ => P.Prime g.val) v.1 p') i.succ)
              = p' := by
            apply funext
            intro i
            exact Fin.cons_succ (α := fun _ => P.Prime g.val) v.1 p' i
          have hhead : ((⟨(Fin.cons (α := fun _ => P.Prime g.val) v.1 p') 0, 0⟩ : P.Particle g.val))
              = v := by
            rw [Fin.cons_zero (α := fun _ => P.Prime g.val) v.1 p']
            exact hmk
          have htail : zeroBirthBatch (P := P) (g := g.val)
              (fun i : Fin b => (Fin.cons (α := fun _ => P.Prime g.val) v.1 p') i.succ)
              = m.erase v := by
            rw [hfun_eq]
            exact hp'
          exact ⟨Fin.cons (α := fun _ => P.Prime g.val) v.1 p',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨hhead, htail⟩⟩, hfun_eq⟩
      have hsum_eq : (m.toFinset.biUnion fun v =>
          Finset.univ.filter fun p : Fin (b + 1) → P.Prime g.val =>
            ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
            zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v).card
          = ∑ v ∈ m.toFinset, (fiberP (P := P) (g := g) (m.erase v) b).card := by
        rw [hcard_sum]
        apply Finset.sum_congr rfl
        intro v hv
        exact hhead_card v hv
      have hrest_eq : ∀ v ∈ m.toFinset,
          (fiberP (P := P) (g := g) (m.erase v) b).card
          = b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial := by
        intro v hv
        have hih := ih <| m.erase v
        rw [ite_eq_left <| herase_valid v hv] at hih
        exact hih
      have hsum_rw : (m.toFinset.biUnion fun v =>
          Finset.univ.filter fun p : Fin (b + 1) → P.Prime g.val =>
            ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
            zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v).card
          = ∑ v ∈ m.toFinset, (b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial) := by
        rw [hsum_eq]
        apply Finset.sum_congr rfl
        intro v hv
        exact hrest_eq v hv
      rw [hsum_rw]
      have hcount_sum : ∑ v ∈ m.toFinset, m.count v = b + 1 := by
        rw [Multiset.toFinset_sum_count_eq, hcard]
      have hDpos : 0 < ∏ w : P.Particle g.val, (m.count w).factorial :=
        Finset.prod_pos fun w _ => Nat.factorial_pos _
      have hsum_univ : ∑ w ∈ (Finset.univ : Finset (P.Particle g.val)), m.count w = b + 1 := by
        rw [Multiset.sum_count_eq_card fun a _ => Finset.mem_univ a, hcard]
      have hDvd : (∏ w : P.Particle g.val, (m.count w).factorial) ∣ (b + 1).factorial := by
        have h1 := Nat.prod_factorial_dvd_factorial_sum (Finset.univ : Finset (P.Particle g.val))
          fun w => m.count w
        rwa [hsum_univ] at h1
      have hterm : ∀ v ∈ m.toFinset,
          (∏ w : P.Particle g.val, (m.count w).factorial)
            * (b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial)
          = (m.count v) * b.factorial := by
        intro v hv
        have hv_mem : v ∈ m := Multiset.mem_toFinset.mp hv
        have hcpos : 0 < m.count v := Multiset.count_pos.mpr hv_mem
        have hcard_erase : (m.erase v).card = b := by
          have hcard2 : (m.erase v).card + 1 = m.card :=
            Multiset.card_erase_add_one hv_mem
          omega
        have hsum_v : ∑ w ∈ (Finset.univ : Finset (P.Particle g.val)), (m.erase v).count w = b := by
          rw [Multiset.sum_count_eq_card fun a_ _ => Finset.mem_univ a_, hcard_erase]
        have hDvd_v : (∏ w : P.Particle g.val, ((m.erase v).count w).factorial) ∣ b.factorial := by
          have h1 := Nat.prod_factorial_dvd_factorial_sum (Finset.univ : Finset (P.Particle g.val))
            fun w => (m.erase v).count w
          rwa [hsum_v] at h1
        have hce : ((m.erase v).count v) + 1 = m.count v := by
          have h1 := Multiset.count_erase_self v m
          omega
        have hfact : (m.count v).factorial
            = m.count v * (((m.erase v).count v).factorial) := by
          rw [← hce]
          exact Nat.factorial_succ _
        have hR_eq : (∏ w ∈ Finset.univ.erase v, (m.count w).factorial)
            = ∏ w ∈ Finset.univ.erase v, (((m.erase v).count w).factorial) := by
          apply Finset.prod_congr rfl
          intro w hw
          have hne : w ≠ v := Finset.ne_of_mem_erase hw
          rw [(Multiset.count_erase_of_ne hne m).symm]
        have hD_eq : (∏ w : P.Particle g.val, (m.count w).factorial)
            = m.count v * ∏ w : P.Particle g.val, (((m.erase v).count w).factorial) := by
          have h1 := Finset.mul_prod_erase (Finset.univ : Finset (P.Particle g.val))
            (fun w => (m.count w).factorial) <| Finset.mem_univ v
          have h2 := Finset.mul_prod_erase (Finset.univ : Finset (P.Particle g.val))
            (fun w => ((m.erase v).count w).factorial) <| Finset.mem_univ v
          rw [← h1, ← h2, hR_eq, hfact]
          ring
        calc (∏ w : P.Particle g.val, (m.count w).factorial)
              * (b.factorial / ∏ w : P.Particle g.val, (((m.erase v).count w).factorial))
            = m.count v * ((∏ w : P.Particle g.val, (((m.erase v).count w).factorial))
              * (b.factorial / ∏ w : P.Particle g.val, (((m.erase v).count w).factorial))) := by
              rw [hD_eq]; ring
          _ = m.count v * b.factorial := by
              rw [Nat.mul_div_cancel' hDvd_v]
      have hmul : (∏ w : P.Particle g.val, (m.count w).factorial)
          * (∑ v ∈ m.toFinset, (b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial))
          = (b + 1).factorial := by
        rw [Finset.mul_sum]
        have hcongr : (∑ v ∈ m.toFinset, (∏ w : P.Particle g.val, (m.count w).factorial)
            * (b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial))
            = ∑ v ∈ m.toFinset, (m.count v) * b.factorial := by
          apply Finset.sum_congr rfl
          intro v hv
          exact hterm v hv
        rw [hcongr, ← Finset.sum_mul, hcount_sum]
        exact (Nat.factorial_succ b).symm
      have hfin : (∏ w : P.Particle g.val, (m.count w).factorial)
          * ((b + 1).factorial / ∏ w : P.Particle g.val, (m.count w).factorial)
          = (b + 1).factorial :=
        Nat.mul_div_cancel' hDvd
      have hcancel := hmul.trans hfin.symm
      exact mul_left_cancel₀ (ne_of_gt hDpos) hcancel
    · rw [ite_eq_right h]
      by_cases hcard : m.card = b + 1
      · have hzero_neg : ¬ ∀ v : P.Particle g.val, v.2 ≠ 0 → m.count v = 0 := by
          intro hzero'
          exact h ⟨hcard, hzero'⟩
        push Not at hzero_neg
        obtain ⟨v, hv1, hv2⟩ := hzero_neg
        have hpos : 0 < m.count v := Nat.pos_of_ne_zero hv2
        have hmem : v ∈ m := Multiset.count_pos.mp hpos
        have hne : ∀ p : Fin (b + 1) → P.Prime g.val,
            ¬ (zeroBirthBatch (P := P) (g := g.val) p = m) := by
          intro p hp
          have hmem_birth : v ∈ zeroBirthBatch (P := P) (g := g.val) p := by
            rw [hp]
            exact hmem
          unfold zeroBirthBatch at hmem_birth
          rw [Multiset.mem_coe] at hmem_birth
          rw [List.mem_ofFn'] at hmem_birth
          obtain ⟨i, hi⟩ := hmem_birth
          cases v with
          | mk q r =>
            have h1 : p i = q := congrArg Sigma.fst hi
            subst h1
            exact hv1 (eq_of_heq (Sigma.mk.inj_iff.mp hi).2).symm
        have hempty : Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
            zeroBirthBatch (P := P) (g := g.val) p = m) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hne p hp
        rw [hempty, Finset.card_empty]
      · have hne : ∀ p : Fin (b + 1) → P.Prime g.val,
          ¬ (zeroBirthBatch (P := P) (g := g.val) p = m) := by
          intro p hp
          have hcard_p : (zeroBirthBatch (P := P) (g := g.val) p).card = b + 1 := birth_card p
          rw [hp] at hcard_p
          exact hcard hcard_p
        have hempty : Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
            zeroBirthBatch (P := P) (g := g.val) p = m) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hne p hp
        rw [hempty, Finset.card_empty]

end
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {F : FixedData} {n : ℕ} {rho : ℝ} {i : Fin <| n + 1}
  {g : P.BigGroup} {s0 t0 : P.Memory g.val}
  {A : Finset <| Fin s0.card} {b : Fin <| t0.card + 1}
  {p : Fin b.val → P.Prime g.val}

/-- eta is positive since visitQ < 1. -/
lemma eta_pos (F : FixedData) (n : ℕ) (i : Fin <| n + 1) : 0 < eta F n i := by
  unfold eta
  have hq : visitQ F.q n i < 1 := by
    unfold visitQ
    by_cases h : i.val = 0 ∨ i.val = n
    · rw [ite_eq_left h]
      have hq0 := F.q_pos
      have hq1 := F.q_lt
      have h := Real.sqrt_lt_sqrt hq0.le hq1
      simpa only [Real.sqrt_one] using h
    · rw [ite_eq_right h]
      exact F.q_lt
  linarith

/-- visitQ is positive since q > 0. -/
lemma visitQ_pos (F : FixedData) (n : ℕ) (i : Fin <| n + 1) : 0 < visitQ F.q n i := by
  unfold visitQ
  by_cases h : i.val = 0 ∨ i.val = n
  · rw [ite_eq_left h]
    exact Real.sqrt_pos.mpr F.q_pos
  · rw [ite_eq_right h]
    exact F.q_pos

/-- tiltedMu is positive from V>0 and baseline>0. -/
lemma tiltedMu_pos {P : PrimeGroups} {F : FixedData} {n : ℕ} {g : P.Group}
    {q : P.Prime g} (hV : 0 < P.V g)
    (hbase : 0 < baselinePrime F n q.val) :
    0 < tiltedMu F P n g q := by
  unfold tiltedMu
  apply inv_pos.mpr
  apply mul_pos
  apply mul_pos
  · exact hV
  · exact Nat.cast_pos.mpr (P.prime g q.val q.property).pos
  · exact hbase

/-- Absolute single weight in positive form. -/
lemma abs_singleWeight_eq {P : PrimeGroups} (F : FixedData) (n : ℕ) (rho : ℝ)
    (hrho : 0 < rho) (i : Fin <| n + 1) (g : P.BigGroup)
    (s0 t0 : P.Memory g.val) (A : Finset <| Fin s0.card) (b : Fin <| t0.card + 1)
    (p : Fin b.val → P.Prime g.val)
    (hV : 0 < P.V g.val)
    (hbase : ∀ q : P.Prime g.val, 0 < baselinePrime F n q.val) :
    |singleWeight F n rho i g s0 t0 A b p| =
    (eta F n i / rho) ^ A.card *
    (visitQ F.q n i / rho ^ (2 : ℕ)) ^
      ((zeroMemoryIndices s0).card - A.card) *
    ((b.val.factorial : ℝ)⁻¹) *
    (eta F n i * P.V g.val / rho) ^ b.val *
    ∏ h : Fin b.val, tiltedMu F P n g.val (p h) := by
  unfold singleWeight
  have heta : 0 < eta F n i := eta_pos F n i
  have hQ : 0 < visitQ F.q n i := visitQ_pos F n i
  have hrho2 : 0 < rho ^ (2 : ℕ) := pow_pos hrho 2
  have hQr : 0 < visitQ F.q n i / rho ^ (2 : ℕ) := div_pos hQ hrho2
  have hfact : 0 < ((b.val.factorial : ℝ)⁻¹) := by
    apply inv_pos.mpr
    exact Nat.cast_pos.mpr <| Nat.factorial_pos b.val
  have hmu : 0 < ∏ h : Fin b.val, tiltedMu F P n g.val (p h) := by
    apply Finset.prod_pos
    intro h _
    exact tiltedMu_pos hV <| hbase _
  have her : 0 < eta F n i / rho := div_pos heta hrho
  have heVr : 0 < eta F n i * P.V g.val / rho :=
    div_pos (mul_pos heta hV) hrho
  -- Rewrite negatives as negations
  have hneg1 : -eta F n i / rho = -(eta F n i / rho) := by ring
  have hneg2 : -eta F n i * P.V g.val / rho = -(eta F n i * P.V g.val / rho) := by ring
  rw [hneg1, hneg2]
  simp only [abs_mul, abs_pow, abs_neg, abs_of_pos her, abs_of_pos heVr,
    abs_of_pos hQr, abs_of_pos hfact, abs_of_pos hmu]

end Erdos821.P3Adj
