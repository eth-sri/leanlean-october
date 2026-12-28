module

public import Erdos821.P3Adj.Factor
public import Erdos821.P3Adj.Basic

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Adj

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {P : PrimeGroups} {g : P.BigGroup} {b : ℕ} (m : P.Memory g.val)

section
variable (m : P.Memory g.val) (b : ℕ)

/-- Birth fiber: ordered prime batches giving multiset `m`. -/
def fiberP : Finset (Fin b → P.Prime g.val) :=
  Finset.univ.filter (fun p => zeroBirthBatch (P := P) (g := g.val) p = m)

/-- Birth multiset must be zero-only and card-correct. -/
def birthValid  :=
  m.card = b ∧ ∀ v, v.2 ≠ 0 → m.count v = 0

end

/-- Every element of a zero-only multiset has zero residue. -/
lemma zero_of_mem_of_valid {m } {b }
    (hvalid : birthValid (P := P) (g := g) m b) {v }
    (hv : v ∈ m) : v.2 = 0 := by
  by_contra hne
  have hpos : 0 < m.count v := Multiset.count_pos.mpr hv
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
    · rw [ite_eq_left h, Multiset.card_eq_zero.mp h.1]
      have hof : ∀ p : Fin 0 → P.Prime g.val,
          zeroBirthBatch (P := P) (g := g.val) p = 0 := by
        intro p
        unfold zeroBirthBatch
        simp
      rw [show Finset.univ.filter (fun p => zeroBirthBatch (P := P) (g := g.val) p = 0) = Finset.univ by grind]
      simp
    · rw [ite_eq_right h]
      by_cases hcard : m.card = 0
      · rw [Multiset.card_eq_zero.mp hcard] at h
        exact absurd ⟨by simp, by simp⟩ h
      · have hne : ∀ p : Fin 0 → P.Prime g.val,
            ¬ zeroBirthBatch (P := P) (g := g.val) p = m := by
          intro p hp
          have hc : (zeroBirthBatch (P := P) (g := g.val) p).card = 0 := birth_card p
          grind
        have hempty : Finset.univ.filter (fun p : Fin 0 → P.Prime g.val =>
            zeroBirthBatch (P := P) (g := g.val) p = m) = ∅ := by
          grind
        grind
  | succ b ih =>
    simp only [fiberP]
    by_cases h : birthValid (P := P) (g := g) m (b + 1)
    · rw [ite_eq_left h]
      obtain ⟨hcard, hzero⟩ := h
      -- Head particle of a valid batch lies in m.toFinset
      rw [show Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val => zeroBirthBatch (P := P) (g := g.val) p = m) = m.toFinset.biUnion (fun v => Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val => (⟨p 0, 0⟩ : P.Particle g.val) = v ∧ zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v)) by
          apply Finset.ext
          intro p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Multiset.mem_toFinset]
          constructor
          · intro hp
            exact ⟨(⟨p 0, 0⟩ : P.Particle g.val), by
                have hmem_multi : (⟨p 0, 0⟩ : P.Particle g.val) ∈
                    zeroBirthBatch (P := P) (g := g.val) p := by
                  unfold zeroBirthBatch
                  simp
                grind, rfl,
              (show ∀ (v : P.Particle g.val) (p : Fin (b + 1) → P.Prime g.val), ⟨p 0, 0⟩ = v → zeroBirthBatch (P := P) (g := g.val) p = m → zeroBirthBatch (P := P) (g := g.val) (fun i => p i.succ) = m.erase v by
                  intro v p hv hp
                  rw [show zeroBirthBatch (P := P) (g := g.val) p = (⟨p 0, 0⟩ : P.Particle g.val) ::ₘ zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) by
                      unfold zeroBirthBatch
                      simp, hv] at hp
                  have herase : v ::ₘ m.erase v = m := Multiset.cons_erase (by
                      have hmem : v ∈ v ::ₘ
                          zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) :=
                        Multiset.mem_cons_self v _
                      grind)
                  exact (Multiset.cons_inj_right v).mp (by grind)) _ p rfl hp⟩
          · rintro ⟨v, hv_mem, hv_eq, htail_eq⟩
            rw [show zeroBirthBatch (P := P) (g := g.val) p = (⟨p 0, 0⟩ : P.Particle g.val) ::ₘ zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) by
                unfold zeroBirthBatch
                simp, hv_eq, htail_eq]
            exact Multiset.cons_erase hv_mem]
      -- Disjoint head fibers; sum via IH
      rw [show (m.toFinset.biUnion (fun v => Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val => (⟨p 0, 0⟩ : P.Particle g.val) = v ∧ zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v))).card = ∑ v ∈ m.toFinset, b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial by
          rw [show (m.toFinset.biUnion (fun v => Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val => (⟨p 0, 0⟩ : P.Particle g.val) = v ∧ zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v))).card = ∑ v ∈ m.toFinset, (fiberP (P := P) (g := g) (m.erase v) b).card by
              rw [show (m.toFinset.biUnion (fun v => Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val => (⟨p 0, 0⟩ : P.Particle g.val) = v ∧ zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v))).card = ∑ v ∈ m.toFinset, (Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val => (⟨p 0, 0⟩ : P.Particle g.val) = v ∧ zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v)).card by
                  apply Finset.card_biUnion
                  intro v hv w hw hvw
                  exact (show ∀ v ∈ m.toFinset, ∀ w ∈ m.toFinset, v ≠ w → Disjoint (Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val => (⟨p 0, 0⟩ : P.Particle g.val) = v ∧ zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v)) (Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val => (⟨p 0, 0⟩ : P.Particle g.val) = w ∧ zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase w)) by
                      intro v _ w _ hvw
                      apply Finset.disjoint_filter.mpr
                      grind) v (Finset.mem_coe.mp hv) w (Finset.mem_coe.mp hw) hvw]
              apply Finset.sum_congr rfl
              intro v hv
              apply Finset.card_bij (fun p _ => (fun i : Fin b => p i.succ))
              · intro p hp
                simp only [fiberP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
                exact hp.2
              · intro p1 hp1 p2 hp2 heq
                have hp1_eq : p1 = Fin.cons (p1 0) (fun i : Fin b => p1 i.succ) := (Fin.cons_self_tail p1).symm
                rw [show p1 0 = p2 0 by rw [show p1 0 = ((⟨p1 0, 0⟩ : P.Particle g.val)).1 from rfl, show p2 0 = (⟨p2 0, 0⟩ : P.Particle g.val).1 from rfl, (Finset.mem_filter.mp hp1).2.1, (Finset.mem_filter.mp hp2).2.1], heq] at hp1_eq
                rw [hp1_eq]
                exact (show p2 = Fin.cons (p2 0) (fun i : Fin b => p2 i.succ) by exact (Fin.cons_self_tail p2).symm).symm
              · intro p' hp'
                simp only [fiberP, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
                -- prime head from particle v
                have hv_zero : v.2 = 0 := zero_of_mem_of_valid ⟨hcard, hzero⟩ (Multiset.mem_toFinset.mp hv)
                have hfun_eq : (fun i : Fin b => (Fin.cons (α := fun _ => P.Prime g.val) v.1 p') i.succ)
                    = p' := by
                  simp
                exact ⟨Fin.cons (α := fun _ => P.Prime g.val) v.1 p',
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    ⟨by
                        rw [Fin.cons_zero (α := fun _ => P.Prime g.val) v.1 p']
                        grind, by
                        rwa [hfun_eq]⟩⟩, hfun_eq⟩]
          apply Finset.sum_congr rfl
          intro v hv
          exact (show ∀ v ∈ m.toFinset, (fiberP (P := P) (g := g) (m.erase v) b).card = b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial by
              intro v hv
              have hih := ih (m.erase v)
              rwa [ite_eq_left ((show ∀ v ∈ m.toFinset, birthValid (P := P) (g := g) (m.erase v) b by
                  intro v hv
                  refine ⟨by
                      have hcard : (m.erase v).card + 1 = m.card :=
                        Multiset.card_erase_add_one (show v ∈ m from Multiset.mem_toFinset.mp hv)
                      omega, fun w hw => ?_⟩
                  have hle : (m.erase v).count w ≤ m.count w :=
                    Multiset.count_le_of_le w (Multiset.erase_le v m)
                  have hz := hzero w hw
                  omega) v hv)] at hih) v hv]
      have hsum_univ : ∑ w ∈ Finset.univ, m.count w = b + 1 := by
        rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a), hcard]
      have hcancel := (show (∏ w : P.Particle g.val, (m.count w).factorial) * ∑ v ∈ m.toFinset, b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial = (b + 1).factorial by
          rw [Finset.mul_sum]
          rw [show ∑ v ∈ m.toFinset, (∏ w : P.Particle g.val, (m.count w).factorial) * (b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial) = ∑ v ∈ m.toFinset, m.count v * b.factorial by
              apply Finset.sum_congr rfl
              intro v hv
              exact (show ∀ v ∈ m.toFinset, (∏ w : P.Particle g.val, (m.count w).factorial) * (b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial) = m.count v * b.factorial by
                  intro v hv
                  have hv_mem := Multiset.mem_toFinset.mp hv
                  have hcpos : 0 < m.count v := Multiset.count_pos.mpr hv_mem
                  have hsum_v : ∑ w ∈ Finset.univ, (m.erase v).count w = b := by
                    rw [Multiset.sum_count_eq_card (fun a_ _ => Finset.mem_univ a_), show (m.erase v).card = b by
                        have hcard2 : (m.erase v).card + 1 = m.card :=
                          Multiset.card_erase_add_one hv_mem
                        omega]
                  have hD_eq : ∏ w : P.Particle g.val, (m.count w).factorial
                      = m.count v * ∏ w : P.Particle g.val, ((m.erase v).count w).factorial := by
                    have h1 := Finset.mul_prod_erase Finset.univ
                      (fun w => (m.count w).factorial) (Finset.mem_univ v)
                    have h2 := Finset.mul_prod_erase Finset.univ
                      (fun w => ((m.erase v).count w).factorial) (Finset.mem_univ v)
                    rw [← h1, ← h2, show ∏ w ∈ Finset.univ.erase v, (m.count w).factorial = ∏ w ∈ Finset.univ.erase v, ((m.erase v).count w).factorial by
                        apply Finset.prod_congr rfl
                        intro w hw
                        rw [(Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hw) m).symm], show (m.count v).factorial = m.count v * ((m.erase v).count v).factorial by
                        rw [← show (m.erase v).count v + 1 = m.count v by
                            have h1 := Multiset.count_erase_self v m
                            omega]
                        exact Nat.factorial_succ _]
                    ring
                  calc _
                      = m.count v * ((∏ w : P.Particle g.val, ((m.erase v).count w).factorial)
                        * (b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial)) := by
                        rw [hD_eq]; ring
                    _ = m.count v * b.factorial := by
                        rw [Nat.mul_div_cancel' (by
                            have h1 := Nat.prod_factorial_dvd_factorial_sum Finset.univ
                              ((m.erase v).count)
                            grind)]) v hv, ← Finset.sum_mul, show ∑ v ∈ m.toFinset, m.count v = b + 1 by rw [Multiset.toFinset_sum_count_eq, hcard]]
          exact (Nat.factorial_succ b).symm).trans (Nat.mul_div_cancel' (show ∏ w : P.Particle g.val, (m.count w).factorial ∣ (b + 1).factorial by
          have h1 := Nat.prod_factorial_dvd_factorial_sum Finset.univ
            m.count
          grind)).symm
      exact mul_left_cancel₀ (ne_of_gt (by positivity)) hcancel
    · rw [ite_eq_right h]
      by_cases hcard : m.card = b + 1
      · have hzero_neg : ¬ ∀ v : P.Particle g.val, v.2 ≠ 0 → m.count v = 0 := by
          intro hzero'
          exact h ⟨hcard, hzero'⟩
        push Not at hzero_neg
        obtain ⟨v, hv1, hv2⟩ := hzero_neg
        have hmem : v ∈ m := Multiset.count_pos.mp (Nat.pos_of_ne_zero hv2)
        have hne : ∀ p : Fin (b + 1) → P.Prime g.val,
            ¬ zeroBirthBatch (P := P) (g := g.val) p = m := by
          intro p hp
          have hmem_birth : v ∈ zeroBirthBatch (P := P) (g := g.val) p := by
            grind
          unfold zeroBirthBatch at hmem_birth
          rw [Multiset.mem_coe] at hmem_birth
          grind
        have hempty : Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
            zeroBirthBatch (P := P) (g := g.val) p = m) = ∅ := by
          grind
        grind
      · have hne : ∀ p : Fin (b + 1) → P.Prime g.val,
          ¬ zeroBirthBatch (P := P) (g := g.val) p = m := by
          intro p hp
          have hcard_p : (zeroBirthBatch (P := P) (g := g.val) p).card = b + 1 := birth_card p
          grind
        have hempty : Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
            zeroBirthBatch (P := P) (g := g.val) p = m) = ∅ := by
          grind
        grind
