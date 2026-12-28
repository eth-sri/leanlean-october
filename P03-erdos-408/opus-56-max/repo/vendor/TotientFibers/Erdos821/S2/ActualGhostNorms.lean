module

public import Erdos821.S2.MemoryMassBounds
public import Erdos821.S2.NormProjection
public import Erdos821.P3Adj.Adjoint
public import Erdos821.P3Rows.GhostRows

/-! Concrete absolute ghost norm bounds, including local birth phases and cutoffs. -/

public section

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

theorem actual_projected_ghost_norm (F) (J n B) (r : MemoryParameters F)
    (hV : ∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hmu : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (i)
    (phi)
    (hphi : ∀ s t c, ‖phi s t c‖ ≤ 1) :
    NormBound (P.memoryMass F J n)
      (projectKernel (fun s => P.memorySize s ≤ B) (memoryGhostKernel F J n r.rho i phi))
      (Real.exp (4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card) := by
  apply normBound_project
  · positivity
  · exact memoryMass_nonneg F J n (fun g => (hV g).1) hb
  · apply scaled_ghost_domination_of_tasks (by
      intro F P J n r hV hbase d hd i s t
      by_cases hcoord : s.1 = t.1 ∧ s.2.1 = t.2.1
      · have hker_st := Erdos821.P3Adj.globalKernel_eq_prod F J n r.rho d i s t hcoord
        have hker_ts := Erdos821.P3Adj.globalKernel_eq_prod F J n r.rho d i t s (by grind)
        have hRevProd : Erdos821.S2Core.ghostReversalFactor d t s =
            ∏ g : P.BigGroup, Erdos821.P3Adj.singleReversal P d g (s.2.2 g) (t.2.2 g) := rfl
        by_cases hsmall : P.smallPhysical s.1 s.2.1
        · have hmass_s : P.memoryMass F J n s =
              (Fintype.card P.SmallResidues : ℝ)⁻¹ *
                (∏ g : P.SmallGroup, P.V g.val ^ (-(J + F.ell) : ℤ)) *
                (∏ g : P.BigGroup, ∏ k, Erdos821.Blueprint.Graph.tiltedMu F P n g.val (s.2.1 g.val k)) *
                ∏ g : P.BigGroup, P.groupMemoryMass F n g.val (s.2.2 g) := by
            unfold Erdos821.Blueprint.Graph.PrimeGroups.memoryMass
            grind
          have hmass_t : P.memoryMass F J n t =
              (Fintype.card P.SmallResidues : ℝ)⁻¹ *
                (∏ g : P.SmallGroup, P.V g.val ^ (-(J + F.ell : ℕ) : ℤ)) *
                (∏ g : P.BigGroup, ∏ k, Erdos821.Blueprint.Graph.tiltedMu F P n g.val (s.2.1 g.val k)) *
                ∏ g : P.BigGroup, P.groupMemoryMass F n g.val (t.2.2 g) := by
            unfold Erdos821.Blueprint.Graph.PrimeGroups.memoryMass
            rw [ite_eq_left (by grind), ← hcoord.2]
          by_cases hmismatch : ∃ g : P.BigGroup, ∃ v : P.Particle g.val,
              ¬ Erdos821.P3Adj.isZeroParticle v ∧ (s.2.2 g).count v ≠ (t.2.2 g).count v
          · obtain ⟨g0, v0, hv0, hne⟩ := hmismatch
            have hmis : ∃ v : P.Particle g0.val,
                ¬ Erdos821.P3Adj.isZeroParticle v ∧ (s.2.2 g0).count v ≠ (t.2.2 g0).count v :=
              ⟨v0, hv0, hne⟩
            have hmis_symm : ∃ v : P.Particle g0.val,
                ¬ Erdos821.P3Adj.isZeroParticle v ∧ (t.2.2 g0).count v ≠ (s.2.2 g0).count v :=
              by grind
            have hprod_st0 : ∏ g : P.BigGroup, Erdos821.P3Adj.singleKernel F n r.rho d i g (s.2.2 g) (t.2.2 g) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ g0) (Erdos821.P3Adj.singleKernel_eq_zero_of_mismatch hmis F n r.rho d i)
            have hprod_ts0 : ∏ g : P.BigGroup, Erdos821.P3Adj.singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ g0) (Erdos821.P3Adj.singleKernel_eq_zero_of_mismatch hmis_symm F n r.rho d i)
            grind
          · push Not at hmismatch
            have hPerGroup : ∀ g : P.BigGroup,
                P.groupMemoryMass F n g.val (s.2.2 g) *
                  Erdos821.P3Adj.singleKernel F n r.rho d i g (s.2.2 g) (t.2.2 g) =
                  Erdos821.P3Adj.singleReversal P d g (s.2.2 g) (t.2.2 g) *
                    (P.groupMemoryMass F n g.val (t.2.2 g) *
                      Erdos821.P3Adj.singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g)) := by
              intro g
              have hrho := r.rho_pos
              have hV : 0 < P.V g.val := ((show ∀ g : P.BigGroup, 0 < P.V g.val by grind) g)
              have hbase := ((fun g q => hbase g q) g)
              rw [Erdos821.P3Adj.singleKernel_eq_image_sum F n r.rho d i g (s.2.2 g) (t.2.2 g) hrho hV hbase, Erdos821.P3Adj.singleKernel_eq_image_sum F n r.rho d i g (t.2.2 g) (s.2.2 g) hrho hV hbase]
              let Ss := Finset.image (Erdos821.S2Core.deleteMemoryIndices (s.2.2 g))
                (Finset.univ.filter (fun A => A ⊆ Erdos821.S2Core.zeroMemoryIndices (s.2.2 g)))
              let St := Finset.image (Erdos821.S2Core.deleteMemoryIndices (t.2.2 g))
                (Finset.univ.filter (fun A => A ⊆ Erdos821.S2Core.zeroMemoryIndices (t.2.2 g)))
              let S := Ss ∪ St
              rw [show ∑ u ∈ Ss, (Erdos821.P3Adj.fiberA (P := P) (g := g) (s.2.2 g) u).card * Erdos821.P3Adj.perU_term F n r.rho d i g (s.2.2 g) (t.2.2 g) u = ∑ u ∈ S, (Erdos821.P3Adj.fiberA (P := P) (g := g) (s.2.2 g) u).card * Erdos821.P3Adj.perU_term F n r.rho d i g (s.2.2 g) (t.2.2 g) u by
                  apply Finset.sum_subset Finset.subset_union_left
                  intro u huS huNot
                  simp only [Erdos821.P3Adj.fiberA_card_eq_zero_of_not_mem (s.2.2 g) u huNot, Nat.cast_zero, zero_mul], show ∑ u ∈ St, (Erdos821.P3Adj.fiberA (P := P) (g := g) (t.2.2 g) u).card * Erdos821.P3Adj.perU_term F n r.rho d i g (t.2.2 g) (s.2.2 g) u = ∑ u ∈ S, (Erdos821.P3Adj.fiberA (P := P) (g := g) (t.2.2 g) u).card * Erdos821.P3Adj.perU_term F n r.rho d i g (t.2.2 g) (s.2.2 g) u by
                  apply Finset.sum_subset Finset.subset_union_right
                  intro u huS huNot
                  simp only [Erdos821.P3Adj.fiberA_card_eq_zero_of_not_mem (t.2.2 g) u huNot, Nat.cast_zero, zero_mul], Finset.mul_sum, Finset.mul_sum, show ∑ u ∈ S, P.groupMemoryMass F n g.val (s.2.2 g) * ((Erdos821.P3Adj.fiberA (P := P) (g := g) (s.2.2 g) u).card * Erdos821.P3Adj.perU_term F n r.rho d i g (s.2.2 g) (t.2.2 g) u) = ∑ u ∈ S, Erdos821.P3Adj.singleReversal P d g (s.2.2 g) (t.2.2 g) * (P.groupMemoryMass F n g.val (t.2.2 g) * ((Erdos821.P3Adj.fiberA (P := P) (g := g) (t.2.2 g) u).card * Erdos821.P3Adj.perU_term F n r.rho d i g (t.2.2 g) (s.2.2 g) u)) by
                  apply Finset.sum_congr rfl
                  intro u _
                  linear_combination Erdos821.P3Adj.perU_mass_eq F n r.rho d i g (s.2.2 g) (t.2.2 g) u hV (by grind) ((show ∀ (g : P.BigGroup) (v : P.Particle g.val), ¬ Erdos821.P3Adj.isZeroParticle v → (s.2.2 g).count v = (t.2.2 g).count v by grind) g), ← Finset.mul_sum]
            have hProd : ∏ g : P.BigGroup,
                P.groupMemoryMass F n g.val (s.2.2 g) *
                  Erdos821.P3Adj.singleKernel F n r.rho d i g (s.2.2 g) (t.2.2 g) =
                ∏ g : P.BigGroup,
                  Erdos821.P3Adj.singleReversal P d g (s.2.2 g) (t.2.2 g) *
                    (P.groupMemoryMass F n g.val (t.2.2 g) *
                      Erdos821.P3Adj.singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g)) := by
              apply Finset.prod_congr rfl
              grind
            have hL : ∏ g : P.BigGroup,
                P.groupMemoryMass F n g.val (s.2.2 g) *
                  Erdos821.P3Adj.singleKernel F n r.rho d i g (s.2.2 g) (t.2.2 g) =
                (∏ g : P.BigGroup, P.groupMemoryMass F n g.val (s.2.2 g)) *
                  ∏ g : P.BigGroup, Erdos821.P3Adj.singleKernel F n r.rho d i g (s.2.2 g) (t.2.2 g) := by
              rw [Finset.prod_mul_distrib]
            have hR1 : ∏ g : P.BigGroup,
                Erdos821.P3Adj.singleReversal P d g (s.2.2 g) (t.2.2 g) *
                  (P.groupMemoryMass F n g.val (t.2.2 g) *
                    Erdos821.P3Adj.singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g)) =
                (∏ g : P.BigGroup, Erdos821.P3Adj.singleReversal P d g (s.2.2 g) (t.2.2 g)) *
                  ∏ g : P.BigGroup, P.groupMemoryMass F n g.val (t.2.2 g) *
                    Erdos821.P3Adj.singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g) := by
              rw [Finset.prod_mul_distrib]
            have hR2 : ∏ g : P.BigGroup, P.groupMemoryMass F n g.val (t.2.2 g) *
                Erdos821.P3Adj.singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g) =
                (∏ g : P.BigGroup, P.groupMemoryMass F n g.val (t.2.2 g)) *
                  ∏ g : P.BigGroup, Erdos821.P3Adj.singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g) := by
              rw [Finset.prod_mul_distrib]
            grind
        · have hsmall_t : ¬ P.smallPhysical t.1 t.2.1 := by
            grind
          have hmass_s0 : P.memoryMass F J n s = 0 := by
            unfold Erdos821.Blueprint.Graph.PrimeGroups.memoryMass
            grind
          have hmass_t0 : P.memoryMass F J n t = 0 := by
            unfold Erdos821.Blueprint.Graph.PrimeGroups.memoryMass
            grind
          grind
      · have hker_st0 : Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n r.rho d i s t = 0 := by
          unfold Erdos821.S2Core.absoluteScaledMemoryGhostKernel
          grind
        have hker_ts0 : Erdos821.S2Core.absoluteScaledMemoryGhostKernel F J n r.rho d i t s = 0 := by
          unfold Erdos821.S2Core.absoluteScaledMemoryGhostKernel
          grind
        grind) GhostRowsTask_proof F J n r hV hb hmu i 1 (Or.inl rfl)
    intro s t
    rw [show absoluteScaledMemoryGhostKernel F J n r.rho 1 i s t = absoluteMemoryGhostKernel F J n r.rho i s t by simp only [absoluteScaledMemoryGhostKernel, absoluteMemoryGhostKernel, one_pow, mul_one]]
    by_cases h : s.1 = t.1 ∧ s.2.1 = t.2.1
    · simp only [memoryGhostKernel, absoluteMemoryGhostKernel, ite_eq_left h]
      calc
        _ ≤ _ :=
          norm_sum_le _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro c _
          by_cases hc : ghostChoiceValid c
          · simp only [ite_eq_left hc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            simpa  using
              mul_le_mul_of_nonneg_left (hphi s t c) (abs_nonneg (ghostChoiceWeight F n r.rho i c))
          · simp only [ite_eq_right hc, norm_zero, le_refl]
    · simp only [memoryGhostKernel, absoluteMemoryGhostKernel, ite_eq_right h, norm_zero, le_refl]
