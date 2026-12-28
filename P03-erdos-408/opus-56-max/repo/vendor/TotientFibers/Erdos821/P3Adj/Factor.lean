module

public import Erdos821.S2.MemoryGhost
public import Erdos821.S2.GhostTasks
public import Erdos821.Blueprint.Graph

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Adj

open Erdos821.Blueprint.Graph Erdos821.S2Core

section
variable {P : PrimeGroups}

def singleWeight (F) (n) (rho) (i)
    (g : P.BigGroup) (s0 t0 : P.Memory g.val)
    (A : Finset (Fin s0.card)) (b : Fin (t0.card + 1))
    (p : Fin b.val → P.Prime g.val)  :=
  (-eta F n i / rho) ^ A.card *
  (visitQ F.q n i / rho ^ 2) ^
    ((zeroMemoryIndices s0).card - A.card) *
  (b.val.factorial : ℝ)⁻¹ *
  (-eta F n i * P.V g.val / rho) ^ b.val *
  ∏ h : Fin b.val, tiltedMu F P n g.val (p h)

def singleValid (g : P.BigGroup) (s0 t0 : P.Memory g.val)
    (A) (b : Fin (t0.card + 1))
    (p : Fin b.val → P.Prime g.val)  :=
  A ⊆ zeroMemoryIndices s0 ∧
    deleteMemoryIndices s0 A + zeroBirthBatch p = t0

def singleKernel (F) (n) (rho d) (i)
    (g) (s0 t0)  :=
  ∑ A : Finset (Fin s0.card), ∑ b : Fin (t0.card + 1),
    ∑ p : Fin b.val → P.Prime g.val,
      if singleValid g s0 t0 A b p then
        |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
      else 0

end

variable {P : PrimeGroups} (F : FixedData) (J n : ℕ) (rho d : ℝ) (i : Fin (n + 1))
  (s t : P.MemoryState (J + F.ell))

lemma globalSummand_eq_prod (c) :
    (if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c else 0) =
    ∏ g : P.BigGroup,
      if singleValid g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g) then
        |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g)| *
          d ^ (c.2.1 g).val
      else 0 := by
  by_cases hvalid : ghostChoiceValid c
  · rw [ite_eq_left hvalid, Finset.prod_congr rfl (fun g _ => ite_eq_left ((show ∀ g, singleValid g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g) from hvalid) g)), show ghostChoiceWeight F n rho i c = ∏ g, singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g) from rfl, Finset.abs_prod, show ghostBirthCount c = ∑ g : P.BigGroup, (c.2.1 g).val from rfl, ← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]
  · rw [ite_eq_right hvalid]
    obtain ⟨g0, hg0⟩ := show ∃ g0 : P.BigGroup, ¬ singleValid g0 (s.2.2 g0) (t.2.2 g0) (c.1 g0) (c.2.1 g0) (c.2.2 g0) by
        by_contra hcon
        push Not at hcon
        exact hvalid hcon
    have hzero : ∏ g : P.BigGroup,
      (if singleValid g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g) then
        |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g)| *
          d ^ (c.2.1 g).val
      else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ g0)
      grind
    grind

lemma globalKernel_eq_prod (hcoord : s.1 = t.1 ∧ s.2.1 = t.2.1) :
    absoluteScaledMemoryGhostKernel F J n rho d i s t =
    ∏ g : P.BigGroup, singleKernel F n rho d i g (s.2.2 g) (t.2.2 g) := by
  unfold absoluteScaledMemoryGhostKernel singleKernel
  rw [ite_eq_left hcoord]
  rw [show ∑ c : GhostChoice s t, (if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c else 0) = ∑ A : (g : P.BigGroup) → Finset (Fin (s.2.2 g).card), ∑ b : (g : P.BigGroup) → Fin ((t.2.2 g).card + 1), ∑ p : (g : P.BigGroup) → Fin (b g).val → P.Prime g.val, ∏ g : P.BigGroup, if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g) then |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g)| * d ^ (b g).val else 0 by
      rw [show ∀ f : GhostChoice s t → ℝ, ∑ c, f c = ∑ A, ∑ b, ∑ p : (g : P.BigGroup) → Fin (b g).val → P.Prime g.val, f (A, ⟨b, p⟩) by
          intro f
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro A _
          rw [Fintype.sum_sigma]]
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      grind [globalSummand_eq_prod]]
  calc
    ∑ A : (g : P.BigGroup) → Finset (Fin (s.2.2 g).card),
      ∑ b : (g : P.BigGroup) → Fin ((t.2.2 g).card + 1),
      ∑ p : (g : P.BigGroup) → Fin (b g).val → P.Prime g.val,
        ∏ g, (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g) then
          |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g)| * d ^ (b g).val else 0)
      = ∑ A : (g : P.BigGroup) → Finset (Fin (s.2.2 g).card),
        ∑ b : (g : P.BigGroup) → Fin ((t.2.2 g).card + 1),
        ∏ g : P.BigGroup, ∑ p_g : Fin (b g).val → P.Prime g.val,
          if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g then
            |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g| * d ^ (b g).val else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        apply Finset.sum_congr rfl
        intro b _
        have h := Finset.prod_univ_sum
          (t := fun g => Finset.univ)
          (f := fun g => fun p_g =>
            (if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g then
              |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g| * d ^ (b g).val
            else 0))
        rw [Fintype.piFinset_univ] at h
        exact h.symm
    _ = ∑ A : (g : P.BigGroup) → Finset (Fin (s.2.2 g).card),
        ∏ g : P.BigGroup, ∑ b_g : Fin ((t.2.2 g).card + 1),
          ∑ p_g : Fin b_g.val → P.Prime g.val,
            if singleValid g (s.2.2 g) (t.2.2 g) (A g) b_g p_g then
              |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) b_g p_g| * d ^ b_g.val else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        have h := Finset.prod_univ_sum
          (t := fun g => Finset.univ)
          (f := (fun g b_g => ∑ p_g : Fin b_g.val → P.Prime g.val, if singleValid g (s.2.2 g) (t.2.2 g) (A g) b_g p_g then |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) b_g p_g| * d ^ b_g.val else 0))
        rw [Fintype.piFinset_univ] at h
        exact h.symm
    _ = ∏ g : P.BigGroup, ∑ A_g : Finset (Fin (s.2.2 g).card),
        ∑ b_g : Fin ((t.2.2 g).card + 1),
        ∑ p_g : Fin b_g.val → P.Prime g.val,
          if singleValid g (s.2.2 g) (t.2.2 g) A_g b_g p_g then
            |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) A_g b_g p_g| * d ^ b_g.val else 0 := by
        have h := Finset.prod_univ_sum
          (t := fun g => Finset.univ)
          (f := (fun g A_g => ∑ b_g : Fin ((t.2.2 g).card + 1), ∑ p_g : Fin b_g.val → P.Prime g.val, if singleValid g (s.2.2 g) (t.2.2 g) A_g b_g p_g then |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) A_g b_g p_g| * d ^ b_g.val else 0))
        rw [Fintype.piFinset_univ] at h
        exact h.symm
